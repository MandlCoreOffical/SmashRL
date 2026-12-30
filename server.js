// SmashRL server. No packages to install: run it with "node server.js".
//
// It does three jobs:
//   1. Serves the game page (the index.html next to this file), so your server's link IS the game.
//   2. Pairs players into 2-player rooms and passes their messages along.
//   3. Keeps the accounts: username, scrambled password, coins, skins and wins.
//
// Why it is quick: the fight runs on the players' own computers. Only button presses travel through here, as
// packets of a few dozen bytes that are forwarded without being opened.
//
// Optional settings (environment variables): PORT (Render sets it for you) MAX (players at once, default 200),
// and for accounts UPSTASH_REDIS_REST_URL and UPSTASH_REDIS_REST_TOKEN (see "accounts" below).
'use strict';
const http = require('http'), crypto = require('crypto'), zlib = require('zlib'), fs = require('fs'), path = require('path');

const PORT = +process.env.PORT || 8080;
const MAX = +process.env.MAX || 200;
const MAX_MESSAGE = 256 * 1024;  // bytes
const MAX_RATE = 400;            // messages a second from one player; what is above it is skipped
const GRACE = 40000;             // ms a player who lost connection has to come back
const BACKLOG = 4 * 1024;        // skip button packets for a player whose connection is this far behind

// ---------- the game page: read once, compressed once ----------
function loadPage() {
  let file = path.join(__dirname, 'index.html');
  if (!fs.existsSync(file)) {
    const other = fs.readdirSync(__dirname).find(f => /\.html?$/i.test(f));
    if (!other) return null;
    file = path.join(__dirname, other);
  }
  const raw = fs.readFileSync(file);
  return { raw, gzip: zlib.gzipSync(raw, { level: 9 }), br: zlib.brotliCompressSync(raw), tag: '"' + crypto.createHash('sha1').update(raw).digest('hex').slice(0, 16) + '"' };
}
const page = loadPage();

// ---------- accounts ----------
// Each account is one record. It is kept in the first of these that is set up:
//   1. an Upstash Redis database (settings UPSTASH_REDIS_REST_URL and UPSTASH_REDIS_REST_TOKEN)
//   2. a file, in the folder named by DATA_DIR (a paid Render disk), or next to this file on your own computer
// Render's free plan wipes files whenever the server sleeps, so there accounts stay off until 1 or 2 is set up.
// Passwords are never stored: only a salted scrypt hash, which cannot be turned back into the password.
const clean = s => String(s || '').trim().replace(/^["']|["']$/g, '');
const DB_URL = clean(process.env.UPSTASH_REDIS_REST_URL).replace(/\/+$/, ''), DB_KEY = clean(process.env.UPSTASH_REDIS_REST_TOKEN);
const DATA_DIR = clean(process.env.DATA_DIR);

async function redis(...command) {
  const r = await fetch(DB_URL, { method: 'POST', headers: { Authorization: 'Bearer ' + DB_KEY, 'Content-Type': 'application/json' }, body: JSON.stringify(command), signal: AbortSignal.timeout(8000) });
  const j = await r.json().catch(() => ({}));
  if (!r.ok || j.error) throw new Error('database: ' + (j.error || r.status));
  return j.result;
}
function fileStore() {
  const file = path.join(DATA_DIR || __dirname, 'accounts.json');
  const all = new Map(fs.existsSync(file) ? Object.entries(JSON.parse(fs.readFileSync(file, 'utf8'))) : []);
  const keep = () => { fs.writeFileSync(file + '.new', JSON.stringify(Object.fromEntries(all)), { mode: 0o600 }); fs.renameSync(file + '.new', file); };
  return {
    get: async k => all.has(k) ? JSON.parse(all.get(k)) : null,
    add: async (k, v) => { if (all.has(k)) return false; all.set(k, JSON.stringify(v)); keep(); return true; },
    set: async (k, v) => { all.set(k, JSON.stringify(v)); keep(); },
    del: async k => { all.delete(k); keep(); },
  };
}
const redisStore = {
  get: async k => { const v = await redis('GET', 'tb:user:' + k); return v ? JSON.parse(v) : null; },
  add: async (k, v) => (await redis('SET', 'tb:user:' + k, JSON.stringify(v), 'NX')) === 'OK',
  set: async (k, v) => { await redis('SET', 'tb:user:' + k, JSON.stringify(v)); },
  del: async k => { await redis('DEL', 'tb:user:' + k); },
};
let db = null;
try { db = DB_URL && DB_KEY ? redisStore : DATA_DIR || !process.env.RENDER ? fileStore() : null; } catch (e) { console.error('accounts file cannot be read, so accounts are off:', e.message); }
if (db === redisStore) redis('PING').then(() => console.log('Accounts are on: the database answers'), e => console.error('Accounts do NOT work, check the two UPSTASH settings:', e.message));
else console.log(db ? 'Accounts are on: kept in a file' : 'Accounts are off: add UPSTASH_REDIS_REST_URL and UPSTASH_REDIS_REST_TOKEN');

const SESSION = 180 * 864e5;                                  // ms a sign-in lasts
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
class Refuse extends Error { constructor(status, text) { super(text); this.status = status; } }

// one password at a time, so that signing in never slows down the fights that pass through here
let line = Promise.resolve(), waiting = 0;
function scramble(password, salt) {
  if (waiting > 20) throw new Refuse(503, 'The server is busy. Try again in a moment');
  waiting++;
  const job = line.then(() => new Promise((ok, no) => crypto.scrypt(password, salt, 32, { N: 16384, r: 8, p: 1 }, (e, k) => e ? no(e) : ok(k.toString('hex')))));
  line = job.then(() => waiting--, () => waiting--);
  return job;
}
const samePassword = async (u, password) => crypto.timingSafeEqual(Buffer.from(await scramble(password, u ? u.salt : 'nobody'), 'hex'), Buffer.from(u ? u.hash : '0'.repeat(64), 'hex')) && !!u;

// how often something was tried in the last 15 minutes
const tries = new Map();
setInterval(() => tries.clear(), 9e5).unref();
const tried = (k, max) => { if ((tries.get(k) || 0) >= max) throw new Refuse(429, 'Too many tries. Wait 15 minutes'); };
const count = k => { if (tries.size < 50000 || tries.has(k)) tries.set(k, (tries.get(k) || 0) + 1); };

// changes to one account wait for each other
const locks = new Map();
function locked(k, fn) {
  const run = (locks.get(k) || Promise.resolve()).then(fn), end = run.catch(() => {});
  locks.set(k, end);
  end.then(() => { if (locks.get(k) === end) locks.delete(k); });
  return run;
}

const whole = (v, min, max) => Number.isFinite(+v) ? Math.min(max, Math.max(min, Math.trunc(+v))) : 0;
const isId = v => typeof v === 'string' && /^[a-z]{1,16}(-[a-z]{1,16}){0,2}$/.test(v);
const small = (o, fn) => { const r = {}; if (o && typeof o === 'object') for (const k of Object.keys(o).slice(0, 60)) if (/^[a-z]{2,10}$/.test(k)) { const v = fn(o[k]); if (v) r[k] = v; } return r; };
// one change made in the game: coins won or spent, things bought, clothes changed, wins counted
function apply(u, op) {
  if (!op || typeof op.id !== 'string' || op.id.length > 40 || u.ids.includes(op.id)) return;
  u.ids = [...u.ids, op.id].slice(-150);
  const coins = whole(op.coins, -1e6, 1e5), own = (Array.isArray(op.own) ? op.own : []).filter(isId).slice(0, 200), fresh = [...new Set(own)].filter(id => !u.own.includes(id));
  const bits = whole(op.bits, -1e6, 1e5), had = u.bits || 0;                                // event coins
  if (u.coins + coins < 0 || had + bits < 0 || own.length && !fresh.length && (coins < 0 || bits < 0)) return;             // already spent or bought on another device
  u.coins = Math.min(1e6, u.coins + coins);
  u.bits = Math.min(1e6, had + bits);
  u.own = [...u.own, ...fresh].slice(0, 400);
  if (op.wear) u.wear = small(op.wear, v => isId(v) ? v : null);
  const add = small(op.stats, v => whole(v, 0, 1e5));
  for (const k in add) u.stats[k] = (u.stats[k] || 0) + add[k];
}
const shown = u => ({ name: u.name, since: u.since, coins: u.coins, bits: u.bits || 0, own: u.own, wear: u.wear, stats: u.stats, ...(u.admin && { admin: true }) });

// The owner's test account: it has every skin and endless coins (only looks, no advantage in a fight). Nobody else can take the name.
// Its first password is kept here in scrambled form only. Change it in the game, under Account settings.
const ADMIN = { name: 'SmashRL', salt: 'b2e7d11a70a1b9be944ac8e39e6e1746', hash: 'c1d107ddad6be7448925cf381fe19b991cf44fb6067d165988dab548f6f80e38' };
const adminKey = ADMIN.name.toLowerCase();
function newSession(u) {
  const t = crypto.randomBytes(32).toString('hex');
  u.s = [...u.s.filter(q => q.at > Date.now() - SESSION), { h: sha(t), at: Date.now() }].slice(-8);
  return u.name.toLowerCase() + '.' + t;
}
const keyOf = token => String(token || '').split('.')[0];
async function signedIn(token) {
  const [k, t] = String(token || '').split('.'), u = /^[a-z0-9]{3,12}$/.test(k) && t ? await db.get(k) : null, h = sha(String(t));
  if (!u || !u.s.some(q => q.h === h && q.at > Date.now() - SESSION)) throw new Refuse(401, 'Please sign in again');
  return [k, u, h];
}
const goodPassword = p => { if (typeof p !== 'string' || p.length < 8 || p.length > 100) throw new Refuse(400, 'The password needs at least 8 characters'); return p; };

const API = {
  async signup(m, ip) {
    const name = String(m.name || '').trim(), k = name.toLowerCase();
    if (!/^[A-Za-z0-9]{3,12}$/.test(name)) throw new Refuse(400, 'The username needs 3 to 12 letters or numbers');
    goodPassword(m.password);
    if (m.password.toLowerCase() === k) throw new Refuse(400, 'The password cannot be the same as the username');
    tried('new ' + ip, 20);
    if (k === adminKey || await db.get(k)) throw new Refuse(409, 'That username is taken');
    count('new ' + ip);
    const salt = crypto.randomBytes(16).toString('hex');
    const u = { name, salt, hash: await scramble(m.password, salt), since: Date.now(), coins: 0, own: [], wear: {}, stats: {}, ids: [], s: [] }, token = newSession(u);
    if (!await db.add(k, u)) throw new Refuse(409, 'That username is taken');
    return { token, me: shown(u) };
  },
  async login(m, ip) {
    const k = String(m.name || '').trim().toLowerCase(), a = `in ${ip} ${k.slice(0, 20)}`, b = 'in ' + ip, c = 'at ' + k.slice(0, 20);
    tried(a, 10); tried(b, 60); tried(c, 100);
    count(a); count(b); count(c);                              // counted before the slow part, so tries sent all at once count too
    let u = /^[a-z0-9]{3,12}$/.test(k) ? await db.get(k) : null;
    const first = k === adminKey && !(u && u.admin);             // the first time the owner signs in
    if (first) u = { ...ADMIN, since: Date.now(), coins: 0, bits: 0, own: [], wear: {}, stats: {}, ids: [], s: [], admin: true };
    if (!await samePassword(u, String(m.password || '').slice(0, 100))) throw new Refuse(403, 'Wrong username or password');
    tries.delete(a); tries.set(b, tries.get(b) - 1); tries.set(c, tries.get(c) - 1);
    return locked(k, async () => { let v = await db.get(k); if (first && !(v && v.admin)) v = u; if (!v || v.hash !== u.hash) throw new Refuse(403, 'Wrong username or password'); const token = newSession(v); await db.set(k, v); return { token, me: shown(v) }; });
  },
  save: m => locked(keyOf(m.token), async () => {
    const [k, u] = await signedIn(m.token), ops = Array.isArray(m.ops) ? m.ops.slice(0, 50) : [];
    if (ops.length) { for (const op of ops) apply(u, op); await db.set(k, u); }
    return { me: shown(u) };
  }),
  logout: m => locked(keyOf(m.token), async () => { const [k, u, h] = await signedIn(m.token); u.s = u.s.filter(q => q.h !== h); await db.set(k, u); return {}; }),
  password: (m, ip) => locked(keyOf(m.token), async () => {
    const [k, u] = await signedIn(m.token), a = `pw ${ip} ${k}`;
    goodPassword(m.fresh); tried(a, 10); count(a);
    if (!await samePassword(u, String(m.password || '').slice(0, 100))) throw new Refuse(403, 'The old password is wrong');
    u.salt = crypto.randomBytes(16).toString('hex'); u.hash = await scramble(m.fresh, u.salt); u.s = [];   // every other device is signed out
    const token = newSession(u); await db.set(k, u); return { token, me: shown(u) };
  }),
  remove: (m, ip) => locked(keyOf(m.token), async () => {
    const [k, u] = await signedIn(m.token), a = `pw ${ip} ${k}`;
    tried(a, 10); count(a);
    if (!await samePassword(u, String(m.password || '').slice(0, 100))) throw new Refuse(403, 'The password is wrong');
    await db.del(k); return {};
  }),
};
function api(req, res, name) {
  const answer = (status, o) => { if (res.headersSent) return; res.writeHead(status, { 'Content-Type': 'application/json', 'Cache-Control': 'no-store' }); res.end(JSON.stringify(o)); };
  if (req.method !== 'POST' || !Object.hasOwn(API, name)) return answer(404, { error: 'Not found' });
  try { if (req.headers.origin && new URL(req.headers.origin).host !== req.headers.host) return answer(403, { error: 'Not allowed from another site' }); } catch (e) { return answer(403, { error: 'Not allowed from another site' }); }
  if (!db) return answer(503, { off: true, error: 'Accounts are not switched on yet on this server' });
  const ip = String(req.headers['cf-connecting-ip'] || String(req.headers['x-forwarded-for'] || '').split(',')[0] || req.socket.remoteAddress).trim().slice(0, 60);
  let size = 0; const parts = [];
  req.on('error', () => {});
  req.on('data', d => { size += d.length; if (size > 65536) { answer(413, { error: 'Too big' }); req.destroy(); } else parts.push(d); });
  req.on('end', async () => {
    try {
      let m; try { m = JSON.parse(Buffer.concat(parts).toString()); } catch (e) { throw new Refuse(400, 'Not understood'); }
      if (!m || typeof m !== 'object') throw new Refuse(400, 'Not understood');
      answer(200, await API[name](m, ip));
    } catch (e) {
      if (e instanceof Refuse) return answer(e.status, { error: e.message });
      console.error('account error:', e.message);
      answer(503, { error: 'The accounts cannot be reached right now. Try again in a moment' });
    }
  });
}

const server = http.createServer((req, res) => {
  const url = req.url.split('?')[0];
  if (url === '/health') {
    res.writeHead(200, { 'Content-Type': 'application/json', 'Cache-Control': 'no-store', 'Access-Control-Allow-Origin': '*' });
    return res.end(JSON.stringify({ game: 'smashrl', players: players.size, rooms: rooms.size, accounts: !!db }));
  }
  if (url.startsWith('/api/')) return api(req, res, url.slice(5));
  if (req.method !== 'GET' && req.method !== 'HEAD') { res.writeHead(405); return res.end(); }
  if (url !== '/' && url !== '/index.html') { res.writeHead(404, { 'Content-Type': 'text/plain' }); return res.end('Not found'); }
    if (!/^https:\/\/mandlcore(offical)?\.github\.io(\/|$)/i.test(String(req.headers.referer || ''))) { res.writeHead(404, { 'Content-Type': 'text/plain', 'Cache-Control': 'no-store' }); return res.end('404 Not found'); }
  if (!page) { res.writeHead(500, { 'Content-Type': 'text/plain' }); return res.end('Upload index.html next to server.js, then deploy again.'); }
  const head = { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache', ETag: page.tag, Vary: 'Accept-Encoding', 'X-Content-Type-Options': 'nosniff' };
  if (req.headers['if-none-match'] === page.tag) { res.writeHead(304, head); return res.end(); }
  const accepts = String(req.headers['accept-encoding'] || '');
  let body = page.raw;
  if (/\bbr\b/.test(accepts)) { body = page.br; head['Content-Encoding'] = 'br'; }
  else if (/\bgzip\b/.test(accepts)) { body = page.gzip; head['Content-Encoding'] = 'gzip'; }
  head['Content-Length'] = body.length;
  res.writeHead(200, head);
  res.end(req.method === 'HEAD' ? undefined : body);
});

// ---------- WebSocket ----------
const TEXT = 1, BINARY = 2, CLOSE = 8, PING = 9, PONG = 10;
const sockets = new Set();

function frame(op, data) {
  const n = data.length, h = n < 126 ? 2 : n < 65536 ? 4 : 10, b = Buffer.allocUnsafe(h + n);
  b[0] = 128 | op;
  if (h === 2) b[1] = n;
  else if (h === 4) { b[1] = 126; b.writeUInt16BE(n, 2); }
  else { b[1] = 127; b.writeUInt32BE(0, 2); b.writeUInt32BE(n, 6); }
  data.copy(b, h);
  return b;
}

class Link {
  constructor(sock) {
    this.sock = sock; this.rest = null; this.parts = []; this.partsSize = 0; this.partsOp = 0;
    this.alive = true; this.count = 0; this.player = null;
    sockets.add(this);
    sock.setNoDelay(true);
    sock.on('data', d => this.read(d));
    sock.on('error', () => this.end());
    sock.on('close', () => this.end());
    sock.on('end', () => this.end());
  }
  write(op, data) { if (this.sock.writable) this.sock.write(frame(op, data)); }
  send(o) { this.write(TEXT, Buffer.from(JSON.stringify(o))); }
  end() {
    if (!sockets.delete(this)) return;
    this.sock.destroy();
    if (this.player) lost(this.player, this);
  }
  read(d) {
    let b = this.rest ? Buffer.concat([this.rest, d]) : d;
    this.rest = null;
    while (b.length >= 2 && sockets.has(this)) {
      const fin = b[0] & 128, op = b[0] & 15, masked = b[1] & 128;
      let n = b[1] & 127, at = 2;
      if (!masked || b[0] & 112) return this.end();          // browsers always mask, and we agreed no extensions
      if (n === 126) { if (b.length < 4) break; n = b.readUInt16BE(2); at = 4; }
      else if (n === 127) { if (b.length < 10) break; if (b.readUInt32BE(2)) return this.end(); n = b.readUInt32BE(6); at = 10; }
      if (n > MAX_MESSAGE) return this.end();
      if (b.length < at + 4 + n) break;
      const data = Buffer.allocUnsafe(n);
      for (let i = 0; i < n; i++) data[i] = b[at + 4 + i] ^ b[at + (i & 3)];
      b = b.subarray(at + 4 + n);
      this.alive = true;
      if (++this.count > MAX_RATE * 10) return this.end();
      if (op === CLOSE) { this.write(CLOSE, data.subarray(0, 2)); return this.end(); }
      if (op === PING) { this.write(PONG, data); continue; }
      if (op === PONG) continue;
      if (op) { this.partsOp = op; this.parts = []; this.partsSize = 0; }
      this.partsSize += n;
      if (this.partsSize > MAX_MESSAGE) return this.end();
      if (fin && op) this.message(op, data);
      else {
        this.parts.push(data);
        if (fin) { const all = Buffer.concat(this.parts); this.parts = []; this.message(this.partsOp, all); }
      }
    }
    if (b.length && sockets.has(this)) this.rest = Buffer.from(b);
  }
  message(op, data) {
    const p = this.player;
    if (op === BINARY) {                                      // button presses: straight to the other player
      if (this.count > MAX_RATE) return;                      // everything arrives at once after a hiccup: every packet repeats what is missing
      const o = p && other(p);
      if (o && o.link && o.link.sock.writableLength < BACKLOG) o.link.write(BINARY, data);
      return;
    }
    let m;
    try { m = JSON.parse(data.toString()); } catch (e) { return; }
    if (!m || typeof m !== 'object') return;
    try { handle(this, m); } catch (e) { console.error('message error:', e); }
  }
}

server.on('upgrade', (req, sock) => {
  const key = req.headers['sec-websocket-key'];
  if (!key || String(req.headers.upgrade).toLowerCase() !== 'websocket') return sock.destroy();
  sock.on('error', () => {});
  if (sockets.size >= MAX + 20) return sock.end('HTTP/1.1 503 Service Unavailable\r\nConnection: close\r\n\r\n');
  const accept = crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
  sock.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
  new Link(sock);
});

setInterval(() => { for (const l of sockets) l.count = 0; }, 1000);
setInterval(() => {                                           // drop connections that died silently
  for (const l of sockets) {
    if (!l.alive) { l.end(); continue; }
    l.alive = false;
    l.write(PING, Buffer.alloc(0));
  }
}, 10000);

// ---------- players and rooms ----------
const players = new Map();   // secret token -> { name, v, link, room, token, timer }
const rooms = new Map();     // code -> { code, open, p: [host, guest] }

const other = p => p.room && p.room.p.find(q => q !== p);
const tell = (p, o) => { if (p && p.link) p.link.send(o); };
const cleanName = s => String(s || '').replace(/[^A-Za-z0-9 ]/g, '').replace(/ +/g, ' ').trim().slice(0, 12) || 'Player';

function newCode() {
  const letters = 'BCDFGHJKLMNPQRSTVWXZ';                     // no vowels, so codes never spell words
  for (;;) {
    let c = '';
    for (let i = 0; i < 4; i++) c += letters[crypto.randomInt(letters.length)];
    if (!rooms.has(c)) return c;
  }
}
function roomInfo(p) {
  const r = p.room, o = other(p);
  tell(p, { t: 'room', code: r.code, open: r.open, host: r.p[0] === p, foe: o ? { name: o.name, away: !o.link } : null });
}
function openRooms(v) {
  const list = [];
  for (const r of rooms.values()) if (r.open && r.p.length === 1 && r.p[0].link && r.p[0].v === v) { list.push({ code: r.code, name: r.p[0].name }); if (list.length >= 30) break; }
  return list;
}
function makeRoom(p, open) {
  leave(p);
  const r = { code: newCode(), open: !!open, p: [p] };
  rooms.set(r.code, r);
  p.room = r;
  roomInfo(p);
}
function join(p, code) {
  const r = rooms.get(String(code || '').toUpperCase().trim());
  if (!r) return tell(p, { t: 'err', m: 'There is no room with that code' });
  if (r === p.room) return roomInfo(p);
  if (r.p.length > 1 || r.half) return tell(p, { t: 'err', m: 'That room is full' });
  if (r.p[0].v !== p.v) return tell(p, { t: 'err', m: 'You two have different versions of the game. Both refresh the page' });
  leave(p);
  r.p.push(p);
  p.room = r;
  r.p.forEach(roomInfo);
}
function leave(p) {
  const r = p.room;
  if (!r) return;
  r.p = r.p.filter(q => q !== p);
  p.room = null;
  if (!r.p.length) return void rooms.delete(r.code);
  tell(r.p[0], { t: 'left', name: p.name });                   // whoever is still here is now the host
  roomInfo(r.p[0]);
}
function remove(p) {
  clearTimeout(p.timer);
  leave(p);
  players.delete(p.token);
}
function lost(p, link) {
  if (p.link !== link) return;                                 // already back on a newer connection
  p.link = null;
  if (!p.room) return remove(p);
  tell(other(p), { t: 'away', on: true });
  p.timer = setTimeout(remove, GRACE, p);
}

// This server restarted (a new version, or Render moved it) while two players were in a room. Both computers still know
// the room and the whole fight, so when they come back the room is made again and the fight goes on.
function revive(link, m) {
  const code = String(m.code || '');
  if (process.uptime() > 300 || players.size >= MAX || !/^[0-9a-f]{32}$/.test(m.token) || !/^[BCDFGHJKLMNPQRSTVWXZ]{4}$/.test(code)) return false;
  let r = rooms.get(code);
  if (r && (!r.half || r.p.length !== 1 || r.hostBack === !!m.host || r.p[0].v !== String(m.v || '').slice(0, 20))) return false;
  const p = link.player = { name: cleanName(m.name), v: String(m.v || '').slice(0, 20), link, room: null, token: m.token, timer: null };
  players.set(p.token, p);
  if (!r) {
    r = { code, open: false, p: [p], half: true, hostBack: !!m.host };
    rooms.set(code, r); p.room = r;
    tell(p, { t: 'hi', token: p.token, name: p.name, back: true, live: true, room: true });
    tell(p, { t: 'away', on: true });
    setTimeout(() => {                                        // the other one never came back
      if (rooms.get(code) !== r || !r.half) return;
      r.half = false;
      tell(r.p[0], { t: 'left', name: '' }); roomInfo(r.p[0]);
    }, GRACE).unref();
    return true;
  }
  r.half = false; r.open = !!m.open; p.room = r;
  if (m.host) r.p.unshift(p); else r.p.push(p);
  tell(p, { t: 'hi', token: p.token, name: p.name, back: true, live: true, room: true });
  r.p.forEach(roomInfo);
  for (const q of r.p) tell(q, { t: 'away', on: !other(q).link });
  return true;
}

function handle(link, m) {
  let p = link.player;
  if (m.t === 'beat') return link.send({ t: 'beat' });         // the game asks if we are still here
  if (!p) {
    if (m.t === 'back' && players.has(m.token)) {              // the same player, after losing connection
      p = players.get(m.token);
      clearTimeout(p.timer);
      const old = p.link;
      p.link = link; link.player = p;
      if (old) { old.player = null; old.end(); }
      tell(p, { t: 'hi', token: p.token, name: p.name, back: true, live: true, room: !!p.room });
      if (p.room && !p.room.half) roomInfo(p);
      return tell(other(p), { t: 'away', on: false });
    }
    if (m.t === 'back') return revive(link, m) || link.send({ t: 'expired' });
    if (m.t !== 'hello') return;
    if (players.size >= MAX) return link.send({ t: 'err', m: 'The server is full. Try again in a minute' });
    p = link.player = { name: cleanName(m.name), v: String(m.v || '').slice(0, 20), link, room: null, token: crypto.randomBytes(16).toString('hex'), timer: null };
    players.set(p.token, p);
    return tell(p, { t: 'hi', token: p.token, name: p.name, online: players.size, rooms: openRooms(p.v), live: true });
  }
  switch (m.t) {
    case 'name': if (!p.room) p.name = cleanName(m.name); break;
    case 'list': tell(p, { t: 'list', online: players.size, rooms: openRooms(p.v) }); break;
    case 'host': makeRoom(p, m.open); break;
    case 'join': join(p, m.code); break;
    case 'quick': {                                            // join someone who is waiting, or wait in an open room
      const r = openRooms(p.v).find(q => !p.room || q.code !== p.room.code);
      if (r) join(p, r.code); else makeRoom(p, true);
      break;
    }
    case 'open': if (p.room && p.room.p[0] === p) { p.room.open = !!m.on; roomInfo(p); } break;
    case 'kick': if (p.room && p.room.p[0] === p && other(p)) { const o = other(p); tell(o, { t: 'kicked' }); leave(o); } break;
    case 'leave': leave(p); break;
    case 'msg': tell(other(p), { t: 'msg', d: m.d }); break;   // lobby chatter between the two players
  }
}

process.on('uncaughtException', e => console.error('unexpected error:', e));
process.on('unhandledRejection', e => console.error('unexpected error:', e));
server.listen(PORT, '0.0.0.0', () => console.log('SmashRL server is on port ' + PORT + (page ? '' : ' (index.html is missing)')));
