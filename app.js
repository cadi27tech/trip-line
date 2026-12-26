import { createTransit, liveOptions } from './transit.js';
import { createNav } from './nav.js';
/* Trip Line - offline trip map. Plain ES module, Leaflet global. */
const $ = (s, el = document) => el.querySelector(s);
const $$ = (s, el = document) => [...el.querySelectorAll(s)];
const esc = (s) => String(s ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const LS = {
  get(k, d) { try { const v = localStorage.getItem(k); return v == null ? d : JSON.parse(v); } catch { return d; } },
  set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); return true; } catch { return false; } },
  del(k) { try { localStorage.removeItem(k); } catch {} },
};
const CITY = {
  ist: { name: 'Istanbul', color: 'var(--c-ist)', hex: '#c63a2f', amap: '', far: 'transit' },
  gz: { name: 'Guangzhou', color: 'var(--c-gz)', hex: '#13866b', amap: '广州', far: 'taxi' },
  hk: { name: 'Hong Kong', color: 'var(--c-hk)', hex: '#1f5fa8', amap: '香港', far: 'metro' },
  sz: { name: 'Shenzhen', color: 'var(--c-sz)', hex: '#0d7c8c', amap: '深圳', far: 'taxi' },
  mo: { name: 'Macau', color: 'var(--c-mo)', hex: '#8f650d', amap: '澳门', far: 'taxi' },
  buc: { name: 'Bucharest', color: 'var(--c-buc)', hex: '#55691c', amap: '', far: 'metro' },   // practice day only
};
const CAT = { stay: 'Stay', move: 'Transport', eat: 'Eat', drink: 'Drink', see: 'See', relax: 'Relax' };
const MODE = {
  walk: { label: 'walk', icon: 'i-walk' }, taxi: { label: 'taxi', icon: 'i-car' }, metro: { label: 'metro', icon: 'i-metro' },
  tram: { label: 'tram', icon: 'i-metro' }, bus: { label: 'bus', icon: 'i-metro' }, transit: { label: 'transit', icon: 'i-metro' },
  train: { label: 'train', icon: 'i-train' }, ferry: { label: 'ferry', icon: 'i-ferry' }, flight: { label: 'flight', icon: 'i-plane' },
};

let NAV = null;              // route planner and live navigation
let TR = null;               // offline public-transport router
let DATA = null;            // decrypted base data
let S = null;               // user state (edits)
let selDate = null;         // selected day
let selUid = null;          // highlighted stop
let over = false;           // the whole-trip view is open instead of one day
let whole = false, showPast = false;
let me = null;              // {lat, lon, acc, t}
let gps = null;             // last real position; differs from me only while pretending to be on the trip
let TEST = null;            // test mode: {kind: 'here' | 'trip', date, off, state, ...}
let heading = null;
let follow = false;
let map, baseCN, baseINT, mode = null, layers = {};
const routeCache = new Map(Object.entries(LS.get('tm.routes', {})));

/* ---------------- geo ---------------- */
const PI = Math.PI, A = 6378245.0, EE = 0.00669342162296594323;
function tLat(x, y) { let r = -100 + 2 * x + 3 * y + 0.2 * y * y + 0.1 * x * y + 0.2 * Math.sqrt(Math.abs(x)); r += (20 * Math.sin(6 * x * PI) + 20 * Math.sin(2 * x * PI)) * 2 / 3; r += (20 * Math.sin(y * PI) + 40 * Math.sin(y / 3 * PI)) * 2 / 3; r += (160 * Math.sin(y / 12 * PI) + 320 * Math.sin(y * PI / 30)) * 2 / 3; return r; }
function tLon(x, y) { let r = 300 + x + 2 * y + 0.1 * x * x + 0.1 * x * y + 0.1 * Math.sqrt(Math.abs(x)); r += (20 * Math.sin(6 * x * PI) + 20 * Math.sin(2 * x * PI)) * 2 / 3; r += (20 * Math.sin(x * PI) + 40 * Math.sin(x / 3 * PI)) * 2 / 3; r += (150 * Math.sin(x / 12 * PI) + 300 * Math.sin(x / 30 * PI)) * 2 / 3; return r; }
function wgs2gcj(lat, lon) {
  let dLat = tLat(lon - 105, lat - 35), dLon = tLon(lon - 105, lat - 35);
  const rad = lat / 180 * PI; let m = Math.sin(rad); m = 1 - EE * m * m; const sm = Math.sqrt(m);
  dLat = (dLat * 180) / ((A * (1 - EE)) / (m * sm) * PI); dLon = (dLon * 180) / (A / sm * Math.cos(rad) * PI);
  return [lat + dLat, lon + dLon];
}
function gcj2wgs(lat, lon) { const [a, b] = wgs2gcj(lat, lon); return [lat * 2 - a, lon * 2 - b]; }
const HK_POLY = [[113.82, 22.15], [114.45, 22.15], [114.45, 22.56], [114.22, 22.56], [114.1, 22.535], [114.03, 22.51], [113.95, 22.495], [113.9, 22.455], [113.82, 22.36]];
const MO_BOX = [113.52, 22.1, 113.6, 22.22];
function inPoly(lon, lat, poly) { let c = false; for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) { const [xi, yi] = poly[i], [xj, yj] = poly[j]; if ((yi > lat) !== (yj > lat) && lon < (xj - xi) * (lat - yi) / (yj - yi) + xi) c = !c; } return c; }
function inMainland(lat, lon) {
  if (lon < 73 || lon > 135 || lat < 18 || lat > 54) return false;
  if (inPoly(lon, lat, HK_POLY)) return false;
  if (lon > MO_BOX[0] && lon < MO_BOX[2] && lat > MO_BOX[1] && lat < MO_BOX[3]) return false;
  return true;
}
function km(a, b) { const R = 6371, dLat = (b.lat - a.lat) * PI / 180, dLon = (b.lon - a.lon) * PI / 180; const x = Math.sin(dLat / 2) ** 2 + Math.cos(a.lat * PI / 180) * Math.cos(b.lat * PI / 180) * Math.sin(dLon / 2) ** 2; return 2 * R * Math.asin(Math.sqrt(x)); }
const disp = (lat, lon) => (mode === 'cn' && inMainland(lat, lon) ? wgs2gcj(lat, lon) : [lat, lon]);
const fmtKm = (k) => (k < 1 ? `${Math.round(k * 100) * 10} m` : `${k < 10 ? k.toFixed(1) : Math.round(k)} km`);
const fmtMin = (m) => { m = Math.round(m); return m < 60 ? `${m} min` : `${Math.floor(m / 60)} h${m % 60 ? ` ${String(m % 60).padStart(2, '0')}` : ''}`; };

/* ---------------- time ---------------- */
const tmin = (t) => { if (!t) return null; const [h, m] = t.split(':').map(Number); return h * 60 + m; };
const fmtT = (m) => { m = Math.round(m); const d = ((m % 1440) + 1440) % 1440; return `${String(Math.floor(d / 60)).padStart(2, '0')}:${String(d % 60).padStart(2, '0')}`; };
// a phone that kept its old time zone after landing: a fresh position says which zone we are really in
const zoneOf = () => (!TEST && me && Date.now() - me.t < 1800e3 ? (me.lon > 95 ? 8 : me.lon > 27.5 && me.lon < 45 && me.lat < 42 ? 3 : null) : null);
const clock = () => { const z = zoneOf(); return new Date(Date.now() + (TEST?.off || 0) + (z == null ? 0 : (z * 60 + new Date().getTimezoneOffset()) * 60e3)); };
const ymd = (d) => `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;
// a night out belongs to the evening it started: until 03:00 it is still the day before (24:30, not 00:30)
const todayStr = () => ymd(new Date(clock().getTime() - 3 * 3600e3));
const nowMin = () => { const d = clock(); return d.getHours() * 60 + d.getMinutes() + (d.getHours() < 3 ? 1440 : 0); };
const dayObj = (date) => DATA.days.find((d) => d.date === date);
const dateLabel = (date) => { const d = new Date(date + 'T12:00:00'); return d.toLocaleDateString('en-GB', { weekday: 'short', day: 'numeric', month: 'short' }); };

/* ---------------- crypto + data ---------------- */
const b64 = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
const ub64 = (u) => btoa(String.fromCharCode(...new Uint8Array(u)));
async function deriveKey(pass, salt, n) {
  const base = await crypto.subtle.importKey('raw', new TextEncoder().encode(pass), 'PBKDF2', false, ['deriveBits']);
  return crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt, iterations: n }, base, 256);
}
async function decryptWith(raw, enc) {
  const key = await crypto.subtle.importKey('raw', raw, 'AES-GCM', false, ['decrypt']);
  const pt = await crypto.subtle.decrypt({ name: 'AES-GCM', iv: b64(enc.i) }, key, b64(enc.c));
  return JSON.parse(new TextDecoder().decode(pt));
}
async function unlock() {
  const enc = await (await fetch('data.enc', { cache: 'no-cache' }).catch(() => fetch('data.enc'))).json();
  const saved = LS.get('tm.key', null);
  if (saved && saved.s === enc.s) { try { return await decryptWith(b64(saved.k), enc); } catch {} }
  const hash = new URLSearchParams(location.hash.slice(1));
  const tryPass = async (pass) => {
    const raw = await deriveKey(pass, b64(enc.s), enc.n);
    const data = await decryptWith(raw, enc);
    LS.set('tm.key', { s: enc.s, k: ub64(raw) });
    return data;
  };
  if (hash.get('k')) {
    try { const d = await tryPass(hash.get('k')); history.replaceState(null, '', location.pathname); return d; } catch {}
  }
  return new Promise((resolve) => {
    $('#lock').hidden = false;
    $('#lock-form').onsubmit = async (e) => {
      e.preventDefault(); $('#lock-err').textContent = 'Checking';
      try { const d = await tryPass($('#lock-pass').value.trim()); $('#lock').hidden = true; resolve(d); }
      catch { $('#lock-err').textContent = 'Wrong passphrase'; }
    };
  });
}

/* state: edited copies of each day's items, custom places */
let uidSeq = 0;
const newUid = () => `u${Date.now().toString(36)}${(uidSeq++).toString(36)}`;
function freshState() {
  const days = {};
  for (const d of DATA.days) days[d.date] = d.items.map((it, i) => ({ ...it, uid: `${d.date}-${i}` }));
  return { v: 1, days, places: {}, todo: Object.fromEntries((DATA.todo || []).filter((t) => t.done).map((t) => [t.id, true])), base: Object.fromEntries(Object.entries(days).map(([d, a]) => [d, JSON.stringify(a)])), prefs: { fromNow: true, theme: 'auto' } };
}
function loadState() {
  const s = LS.get('tm.state', null);
  if (!s || s.v !== 1) return freshState();
  const f = freshState(); s.days = s.days || {};
  // plan updates: a day the user never touched follows the new plan, an edited day keeps the edits
  if (!s.base) { const it = s.days['2027-01-01']?.find((x) => x.uid === '2027-01-01-0'); if (it?.t === '09:45') it.t = '09:30'; }
  const bare = (a) => JSON.stringify(a.map(({ done, at, ...x }) => x)), today = todayStr(); s.news = { ...s.news };
  for (const d of Object.keys(f.days)) {
    const old = s.base?.[d]; if (!s.days[d]) { s.days[d] = f.days[d]; continue; }
    if (!old || old === f.base[d] || d < today) continue;
    if (bare(s.days[d]) === bare(JSON.parse(old))) s.days[d] = carryTicks(s.days[d], f.days[d]);
    else {      // edited: keep the edits, but correct the booked times the user never changed
      const was = new Map(JSON.parse(old).map((x) => [x.uid, x]));
      for (const it of s.days[d]) { const o = was.get(it.uid), n = o && o.p === it.p && o.f && it.t === o.t && f.days[d].filter((x) => x.p === it.p && x.f).sort((x, y) => Math.abs(tmin(x.t) - tmin(o.t)) - Math.abs(tmin(y.t) - tmin(o.t)))[0]; if (n) for (const k of ['t', 'by', 'dep', 'plan', 'bag', 'x']) { if (n[k] == null) delete it[k]; else it[k] = n[k]; } }
      s.news[d] = 1;
    }
  }
  return { ...f, ...s, todo: { ...f.todo, ...s.todo }, base: f.base, prefs: { ...f.prefs, ...s.prefs } };
}
// a newer plan for a day: what was already done there stays done
function carryTicks(from, to) { const left = [...from]; return to.map((x) => { const i = left.findIndex((y) => y.p === x.p); if (i < 0) return x; const [y] = left.splice(i, 1); return { ...x, ...(y.done ? { done: true } : {}), ...(y.at != null ? { at: y.at } : {}) }; }); }
let fullSaid = false;
function save() {
  if (TEST) { TEST.state = S; LS.set('tm.test', TEST); return; }
  if (LS.set('tm.state', S)) return;
  LS.del('tm.routes'); if (!LS.set('tm.state', S) && !fullSaid) { fullSaid = true; alert('The phone storage is full. Changes to the plan are not being saved.'); }
}
const POI = {};
const P = (id) => S.places[id] || DATA.places[id] || POI[id];
const allPlaces = () => ({ ...DATA.places, ...S.places });

/* ---------------- legs + schedule ---------------- */
function legKey(m, a, b) { return `${m}:${a.lat.toFixed(5)},${a.lon.toFixed(5)};${b.lat.toFixed(5)},${b.lon.toFixed(5)}`; }
function estimateLeg(a, b, via, city) {
  const k = km(a, b);
  if (via === 'ferry') { const plan = TR?.best(a, b, 'ferry'); if (plan?.rides.some((r) => r.mode === 'ferry')) return { mode: 'ferry', km: k, min: plan.min, plan }; }
  if (['train', 'ferry', 'flight'].includes(via)) return { mode: via, km: k, min: null, scheduled: true };
  if (k < 0.03) return { mode: 'walk', km: 0, min: 0 };
  let m = via;
  if (!m) m = k <= 1.4 ? 'walk' : (CITY[city]?.far || 'taxi');
  if (m === 'car') m = 'taxi';
  if (['metro', 'tram', 'transit'].includes(m)) { const plan = TR?.best(a, b, m); if (plan) return { mode: m, km: k, min: plan.min, plan }; }
  let min;
  if (m === 'walk') min = k * 1.3 / 4.6 * 60;
  else if (m === 'taxi') { const r = k * 1.35; min = r / Math.min(75, 24 + r * 0.9) * 60 + 8; } // city streets slow, expressways fast
  else if (m === 'bus') { const r = k * 1.3; min = r / Math.min(60, 22 + r * 0.8) * 60 + 12; }
  else min = k * 1.2 / (28 + Math.min(k, 20) * 0.6) * 60 + 12; // metro, tram, transit; long lines run faster
  const cached = routeCache.get(legKey(m === 'walk' ? 'foot' : 'car', a, b));
  if (cached && (m === 'walk' || m === 'taxi')) min = m === 'walk' ? cached.min : cached.min * 1.25 + 6;
  return { mode: m, km: cached && (m === 'walk' || m === 'taxi') ? cached.km : k, exact: !!cached, min: Math.max(1, Math.round(min)) };
}
function cityOf(p) { return p.c; }

// left out of the timing: skipped by the user, or listed under "If there's time"
const off = (it) => !!(it.skip || it.o);
const LATE = 5;
const closeMin = (p) => { const c = tmin(p.close); return c == null ? null : c < 360 ? c + 1440 : c; };
const DAYS = ['Sundays', 'Mondays', 'Tuesdays', 'Wednesdays', 'Thursdays', 'Fridays', 'Saturdays'];
// opening hours against the planned visit: closed that weekday, already closed, or closing while we are there
function shutNote(p, date, start, end) {
  if (p.off != null && new Date(`${date}T12:00`).getDay() === p.off) return { bad: 1, t: `Closed on ${DAYS[p.off]}` };
  const c = closeMin(p); if (c == null) return null;
  return start >= c - 5 ? { bad: 1, t: `Closes at ${p.close}` } : end > c + 5 ? { t: `Closes at ${p.close}` } : null;
}
const reach = (it) => ((it.d || 0) >= 90 ? 1 : (it.d || 0) >= 60 ? 0.5 : 0.35);      // big places: walking around inside is not leaving
// how long a booking holds us: from the time we should be there, or from the opening if that is later
const holds = (it, p, t) => { const o = tmin(p.open); return (o != null && o > t && o - t < 240 ? o - t : 0) + (p.cat === 'move' && !it.d ? 90 : it.d || 0); };
const atBooking = (it, p, t, now) => !!me && it.f && t != null && t <= now && now < t + holds(it, p, t) && km(me, p) < (p.cat === 'move' ? 0.5 : 0.2);      // app opened while already there
function schedule(date, { fromNow } = {}) {
  const items = S.days[date] || [];
  const isToday = date === todayStr();
  const useNow = fromNow && isToday;
  const rows = [];
  let prevP = null, prevEnd = null, lastStart = -1, nowInserted = false;
  // a booking whose start time has passed means everything before it is behind us, even if nothing was ticked
  const now = nowMin(); let behind = -1, busyUntil = 0;
  if (useNow) items.forEach((it, i) => { let t = tmin(it.t); if (t != null && t < 180) t += 1440; if (!it.f || off(it) || t == null || t > now) return;
    const p = P(it.p), end = t + holds(it, p, t), there = it.done || it.at != null || !me || now >= end || km(me, p) < (p.cat === 'move' ? 2.5 : 0.8);
    const here = !it.done && (it.at != null || atBooking(it, p, t, now));
    if (there) { behind = here ? i - 1 : i; busyUntil = here ? 0 : end; } else { behind = i - 1; busyUntil = 0; }   // late and still on the way: this booking is next, not done
  });
  // well on the way to a ferry, train or plane: whatever came just before it is behind us, the bags too
  if (useNow && me) items.forEach((it, j) => { const t = tmin(it.t), p = P(it.p); if (!it.f || off(it) || p.cat !== 'move' || t == null || t <= now || ['train', 'ferry', 'flight'].includes(it.via)) return;
    let i = j - 1; while (i > behind && off(items[i])) i--; if (i <= behind) return;
    const q = P(items[i].p), qt = tmin(items[i].t); if (qt != null && qt + (items[i].d || 0) + 15 < now && km(me, q) > 3 && km(me, p) < km(q, p) * 0.9) behind = i;
  });
  if (useNow && !me) schedule(date, {}).rows.forEach((r, i) => { if (!r.skipped && r.end <= now && i < items.length - 1) behind = Math.max(behind, i); });      // no location: follow the clock
  const firstLive = useNow ? items.findIndex((it, i) => i > behind && !it.done && !off(it) && !(i === 0 && !it.d && !it.f && items.length > 1 && !(tmin(it.t) > now + 40))) : -1;      // the start of the day is not a stop, except in the night before
  items.forEach((it, idx) => {
    const p = P(it.p);
    const row = { it, p, idx, leg: null, late: 0, wait: 0 };
    if (off(it)) { row.skipped = true; rows.push(row); return; }
    if (useNow && firstLive > 0 && idx < firstLive && me) { row.past = true; row.start = row.end = tmin(it.t) ?? 0; prevP = p; rows.push(row); return; }
    let target = tmin(it.t);
    if (target != null && (target < 180 || (lastStart >= 0 && target < lastStart - 360))) target += 1440;      // days start after 03:00
    let arrive;
    const since = it.at ?? (atBooking(it, p, target, now) ? target : null);
    if (useNow && idx === firstLive && me && since != null && km(me, p) < reach(it)) {      // already there: the visit started when we arrived, not now
      const start = Math.max(since, it.f && target != null ? target : 0);
      Object.assign(row, { here: true, isNow: true, arrive: since, start, end: Math.max(now, start + (it.d || 0)) });
      lastStart = start; prevP = p; prevEnd = row.end; rows.push(row); return;
    }
    if (useNow && idx === firstLive && me) {
      row.fromMe = true; row.from = me;
      const leg = estimateLeg(me, p, km(me, p) <= 1 && !['train', 'ferry', 'flight'].includes(it.via) ? 'walk' : it.via, p.c);      // no tram for a few hundred metres
      if (it.lm && km(me, p) > 25) leg.min = it.lm;
      row.leg = leg; arrive = leg.scheduled && target != null ? target : Math.max(now, busyUntil) + (leg.min ?? 0);
      if (lastStart >= 0 && arrive < lastStart - 360) arrive += 1440;
      nowInserted = true;
    } else if (prevP == null) {
      arrive = target ?? (useNow && idx === firstLive ? nowMin() : 9 * 60);
    } else {
      const leg = estimateLeg(prevP, p, it.via, p.c); if (it.lm) leg.min = it.lm;      // a coach with a known travel time
      row.leg = leg; row.from = prevP;
      arrive = leg.scheduled && target != null ? target : prevEnd + (leg.min ?? 0);
    }
    let start = arrive;
    if (target != null && (it.f || prevP == null)) { start = Math.max(arrive, target); row.wait = Math.max(0, target - arrive); const by = tmin(it.by); row.late = it.f ? Math.max(0, arrive - (by != null ? Math.max(by + (by < target - 360 ? 1440 : 0), target) : target)) : 0; }
    const open = tmin(p.open);
    if (open != null && start < open && start > open - 240) { row.wait += open - start; start = open; }
    row.arrive = arrive; row.start = start; row.end = start + (it.d || 0); row.shut = shutNote(p, date, start, row.end);
    row.isNow = useNow && idx === firstLive;
    lastStart = start; prevP = p; prevEnd = row.end;
    rows.push(row);
  });
  return { rows, nowInserted };
}

/* ---------------- optimizer ---------------- */
function dayCost(items, date) {
  const saved = S.days[date]; S.days[date] = items;
  const { rows } = schedule(date, { fromNow: false });
  S.days[date] = saved;
  let cost = 0;
  for (const r of rows) { if (r.skipped) continue; cost += (r.leg?.min ?? 0) + r.wait * 0.6 + r.late * 12; }
  return cost;
}
function permutations(arr) { if (arr.length <= 1) return [arr]; const out = []; arr.forEach((x, i) => { for (const p of permutations([...arr.slice(0, i), ...arr.slice(i + 1)])) out.push([x, ...p]); }); return out; }
function optimizeDay(date, { fromNow } = {}) {
  const items = S.days[date];
  const isToday = date === todayStr();
  const startIdx = fromNow && isToday ? Math.max(0, items.findIndex((it) => !it.done && !off(it))) : 0;
  const head = items.slice(0, startIdx), rest = items.slice(startIdx).filter((it) => !off(it)), parked = items.slice(startIdx).filter(off);
  // anchors: fixed items, the first item, the last item, and anything with a scheduled (train/ferry/flight) arrival
  const isAnchor = (it, i, arr) => it.f || i === 0 && head.length === 0 || i === arr.length - 1 || it.bag || ['stay', 'move'].includes(P(it.p).cat) || ['train', 'ferry', 'flight'].includes(it.via) || it.done;
  const out = [];
  let seg = [];
  const flush = () => {
    if (seg.length <= 1) { out.push(...seg); seg = []; return; }
    const prefix = [...head, ...out];
    let best = seg, bestCost = Infinity;
    if (seg.length <= 7) {
      for (const perm of permutations(seg)) { const c = dayCost([...prefix, ...perm], date); if (c < bestCost) { bestCost = c; best = perm; } }
    } else {
      best = [...seg]; bestCost = dayCost([...prefix, ...best], date); let improved = true;
      while (improved) { improved = false; for (let i = 0; i < best.length - 1; i++) for (let j = i + 1; j < best.length; j++) { const cand = [...best.slice(0, i), ...best.slice(i, j + 1).reverse(), ...best.slice(j + 1)]; const c = dayCost([...prefix, ...cand], date); if (c < bestCost - 0.5) { best = cand; bestCost = c; improved = true; } } }
    }
    out.push(...best); seg = [];
  };
  rest.forEach((it, i) => { if (isAnchor(it, i, rest)) { flush(); out.push(it); } else seg.push(it); });
  flush();
  const before = dayCost(items, date);
  const next = [...head, ...out];
  for (const it of parked) { const i = items.indexOf(it), prev = items.slice(0, i).reverse().find((x) => next.includes(x)); next.splice(prev ? next.indexOf(prev) + 1 : head.length, 0, it); }      // left-out stops stay behind the stop they followed
  const after = dayCost(next, date);
  if (after < before - 0.5) { S.days[date] = next; save(); return { changed: true, saved: Math.round(before - after) }; }
  return { changed: false, saved: 0 };
}
function makeFit(date, dry) {
  const changed = [];
  for (let guard = 0; guard < 25; guard++) {
    const { rows } = schedule(date, { fromNow: S.prefs.fromNow });
    const late = rows.find((r) => !r.skipped && !r.past && r.it.f && r.late >= LATE);
    if (!late) break;
    const cands = rows.filter((r) => !r.skipped && !r.past && !r.here && !r.it.f && !r.it.done && r.idx < late.idx && r.it.d > 0 && r.p.cat !== 'stay' && r.p.cat !== 'move');
    if (!cands.length) break;
    let best = null, bestScore = Infinity;
    for (const c of cands) {
      c.it.skip = true;
      const after = schedule(date, { fromNow: S.prefs.fromNow }).rows.find((x) => x.it.uid === late.it.uid);
      c.it.skip = false;
      const score = after.late + c.it.d * 0.05;
      if (score < bestScore) { bestScore = score; best = c; }
    }
    best.it.skip = true; changed.push(best.it);
  }
  // second pass: bring back skipped stops (closest to the booking first) while every booking still fits
  const fits = () => !schedule(date, { fromNow: S.prefs.fromNow }).rows.some((r) => !r.skipped && !r.past && r.it.f && r.late >= LATE);
  for (const it of [...changed].reverse()) { it.skip = false; if (!fits()) it.skip = true; }
  const skipped = changed.filter((it) => it.skip).map((it) => P(it.p).n);
  if (changed.length && !dry) save();
  return skipped;
}
// what leaving stops out would do, without changing the plan
function fitAdvice(date) {
  const keep = JSON.stringify(S.days[date]), names = makeFit(date, true);
  const ok = !schedule(date, { fromNow: S.prefs.fromNow }).rows.some((r) => !r.skipped && !r.past && r.it.f && r.late >= LATE);
  S.days[date] = JSON.parse(keep); return { names, ok };
}
// put a left-out stop back in its own place in the day. If the day gets too full, the warning says so
function addBack(date, uid) {
  const a = S.days[date], it = a.find((x) => x.uid === uid); if (!it) return; delete it.o; delete it.skip; delete it.done; delete it.at;
  const live = date === todayStr() ? schedule(date, { fromNow: true }).rows.find((r) => r.isNow && r.it !== it) : null, i = a.indexOf(it), l = live ? a.indexOf(live.it) : -1;
  if (i < l) { a.splice(i, 1); a.splice(l, 0, it); }      // its place has passed: right after the stop we are on
  save();
}
function bestInsertIndex(date, newItem) {
  const items = S.days[date]; let best = items.length, bestCost = Infinity;
  const live = date === todayStr() ? items.findIndex((it, i) => i && !it.done && !off(it)) : -1;      // never before the stop we are on
  const end = items.length > 1 && ['stay', 'move'].includes(P(items[items.length - 1].p).cat) ? items.length - 1 : items.length; if (live > end) return items.length; best = end;      // not after the last hotel or the airport
  for (let i = Math.max(1, live); i <= end; i++) { const cand = [...items.slice(0, i), newItem, ...items.slice(i)]; const c = dayCost(cand, date); if (c < bestCost) { bestCost = c; best = i; } }
  return best;
}

/* ---------------- routing (OSRM, cached) ---------------- */
const routeQueue = []; let routeBusy = 0;
function persistRoutes() { const o = {}; let n = 0; for (const [k, v] of [...routeCache].reverse()) { if (n++ > 400) break; o[k] = v; } LS.set('tm.routes', o); }
function fetchRoute(profile, a, b) {
  const key = legKey(profile, a, b);
  if (routeCache.has(key)) return Promise.resolve(routeCache.get(key));
  return new Promise((resolve) => { routeQueue.push({ profile, a, b, key, resolve }); pumpRoutes(); });
}
function pumpRoutes() {
  if (NAV?.nav || NAV?.route) { if (routeQueue.length) setTimeout(pumpRoutes, 3000); return; }   // live directions go first on the free route server
  while (routeBusy < 1 && routeQueue.length) {
    const job = routeQueue.shift(); routeBusy++;
    const base = job.profile === 'foot' ? 'https://routing.openstreetmap.de/routed-foot/route/v1/foot/' : 'https://routing.openstreetmap.de/routed-car/route/v1/driving/';
    const ctl = new AbortController(), tm = setTimeout(() => ctl.abort(), 12000);
    fetch(`${base}${job.a.lon},${job.a.lat};${job.b.lon},${job.b.lat}?overview=full&geometries=geojson`, { signal: ctl.signal })
      .then((r) => { if (r.status === 429) { job.tries = (job.tries || 0) + 1; if (job.tries < 3) { setTimeout(() => { routeQueue.unshift(job); pumpRoutes(); }, 4000 * job.tries); return { retry: 1 }; } return {}; } return r.json(); })
      .then((j) => {
        if (j?.retry) return 'retry';
        const rt = j.routes?.[0]; if (!rt) return null;
        let coords = rt.geometry.coordinates; if (coords.length > 240) { const step = Math.ceil(coords.length / 240); coords = coords.filter((_, i) => i % step === 0 || i === coords.length - 1); }
        const v = { min: rt.duration / 60, km: rt.distance / 1000, g: coords.map(([x, y]) => [+y.toFixed(5), +x.toFixed(5)]) };
        routeCache.set(job.key, v); persistRoutes(); return v;
      })
      .catch(() => null)
      .then((v) => { clearTimeout(tm); if (v === 'retry') { routeBusy--; return; } setTimeout(() => { routeBusy--; job.resolve(v); pumpRoutes(); }, 1100); });
  }
}
let refineTimer = null;
function refineDay(date) {
  const { rows } = schedule(date, { fromNow: S.prefs.fromNow });
  const jobs = [];
  let prev = null;
  for (const r of rows) {
    if (r.skipped) continue;
    const from = r.fromMe ? me : prev;
    if (from && r.leg && (r.leg.mode === 'walk' || r.leg.mode === 'taxi') && r.leg.km > 0.03) {
      const prof = r.leg.mode === 'walk' ? 'foot' : 'car';
      if (!routeCache.has(legKey(prof, from, r.p))) jobs.push(fetchRoute(prof, from, r.p));
    }
    prev = r.p;
  }
  if (!jobs.length) return;
  Promise.all(jobs).then(() => { clearTimeout(refineTimer); refineTimer = setTimeout(() => { if (selDate === date && !over) { renderDay(); drawDay(); } }, 150); });
}

/* ---------------- map ---------------- */
function initMap() {
  map = L.map('map', { zoomControl: false, attributionControl: true, zoomSnap: 0.5, worldCopyJump: true });
  baseCN = L.tileLayer('https://webrd0{s}.is.autonavi.com/appmaptile?lang=en&size=1&scale=1&style=8&x={x}&y={y}&z={z}', { subdomains: '1234', maxZoom: 20, maxNativeZoom: 18, attribution: '&copy; AutoNavi' });
  baseINT = L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png', { maxZoom: 20, maxNativeZoom: 19, attribution: '&copy; <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a> contributors' });
  layers.pins = L.layerGroup().addTo(map);
  layers.route = L.layerGroup().addTo(map);
  layers.stops = L.layerGroup().addTo(map);
  layers.me = L.layerGroup().addTo(map);
  layers.temp = L.layerGroup().addTo(map);
  layers.near = L.layerGroup().addTo(map);
  map.on('moveend', checkMode);
  map.attributionControl.setPrefix(false).setPosition('bottomleft');
  map.on('zoomend', () => { drawPins(); placeStops(); });
  map.on('dragstart', () => { looked = true; NAV?.onDrag(); if (follow) { follow = false; $('#btn-locate').classList.remove('on'); } });
}
function setMode(m, centerWgs, zoom) {
  if (m === mode) return;
  mode = m;
  if (m === 'cn') { map.removeLayer(baseINT); baseCN.addTo(map); } else { map.removeLayer(baseCN); baseINT.addTo(map); }
  if (centerWgs) map.setView(disp(centerWgs[0], centerWgs[1]), zoom ?? map.getZoom(), { animate: false });
  drawAll();
}
function centerWgs() { const c = map.getCenter(); return mode === 'cn' && inMainland(...gcj2wgs(c.lat, c.lng)) ? gcj2wgs(c.lat, c.lng) : [c.lat, c.lng]; }
function checkMode() { if (!mode) return; const [lat, lon] = centerWgs(); const want = inMainland(lat, lon) ? 'cn' : 'int'; if (want !== mode) setMode(want, [lat, lon]); }
function flyToWgs(lat, lon, z, lift = 0) {      // lift: keep the point above a card that covers the lower part of the screen
  const want = inMainland(lat, lon) ? 'cn' : 'int';
  if (want !== mode) setMode(want, [lat, lon], z);
  const zoom = z ?? Math.max(map.getZoom(), 16); const pt = map.project(disp(lat, lon), zoom).add([0, innerHeight * lift]);
  map.flyTo(map.unproject(pt, zoom), zoom, { duration: 0.6 });
}
function fitWgs(points, pad = true, maxZoom = 16) {
  if (!points.length) return;
  const midLat = points.reduce((s, p) => s + p.lat, 0) / points.length, midLon = points.reduce((s, p) => s + p.lon, 0) / points.length;
  const want = inMainland(midLat, midLon) ? 'cn' : 'int';
  if (want !== mode) setMode(want, [midLat, midLon], 13);
  const b = L.latLngBounds(points.map((p) => disp(p.lat, p.lon)));
  layout(); const side = wide();
  map.fitBounds(b, { paddingTopLeft: side ? [468, 32] : [28, topB + 48], paddingBottomRight: [76, (pad && !side ? Math.min(visible, snaps().half) : 0) + 28], maxZoom, animate: true });
}
function markerIcon(n, color, cls = '', up = 0) { return L.divIcon({ className: '', html: `<div class="mk ${cls}" style="--mc:${color}">${n}</div>`, iconSize: [26, 26], iconAnchor: [13, 13 + up] }); }

function drawPins() {
  layers.pins.clearLayers();
  if (!map || over || map.getZoom() < 14.5) return;      // other saved places: only close up, and never crowding a stop of the day
  const inDay = new Set((S.days[selDate] || []).filter((it) => !off(it)).map((it) => it.p)), z = map.getZoom(), px = (p) => map.project(disp(p.lat, p.lon), z), stops = [...inDay].map(P).filter(Boolean).map(px);
  for (const [id, p] of Object.entries(allPlaces())) {
    if (inDay.has(id)) continue; const q = px(p); if (stops.some((x) => x.distanceTo(q) < 28)) continue;
    const m = L.marker(disp(p.lat, p.lon), { icon: L.divIcon({ className: '', html: `<div class="pin" style="--mc:${CITY[p.c].hex}"></div>`, iconSize: [12, 12], iconAnchor: [6, 6] }), keyboard: false, title: p.n });
    m.on('click', () => openPlace(id));
    layers.pins.addLayer(m);
  }
}
function dayGroups(rows) {
  const groups = [[]];
  for (const r of rows) { if (r.skipped) continue; if (r.leg && r.leg.mode === 'flight') groups.push([]); groups[groups.length - 1].push(r); }
  return groups.filter((g) => g.length);
}
function drawDay() {
  layers.route.clearLayers(); marks = []; placeStops();
  if (!selDate) return; if (over) { drawTrip(); return; }
  const isToday = selDate === todayStr();
  const d = dayObj(selDate);
  const { rows } = schedule(selDate, { fromNow: S.prefs.fromNow });
  const seen = new Map(); let n = 0, prev = null;
  for (const r of rows) {
    if (r.skipped) continue; n++;
    const color = CITY[r.p.c].hex;
    const from = r.fromMe ? me : prev;
    if (from && r.leg && r.leg.mode !== 'flight' && r.leg.km > 0.03) {
      if (r.leg.plan) transitLines(r.leg.plan, layers.route, r.it.done || r.past || (isToday && !r.isNow));
      const prof = r.leg.mode === 'walk' ? 'foot' : r.leg.mode === 'taxi' ? 'car' : null;
      const cached = prof && routeCache.get(legKey(prof, from, r.p));
      const pts = cached ? cached.g.map(([la, lo]) => disp(la, lo)) : [disp(from.lat, from.lon), disp(r.p.lat, r.p.lon)];
      const done = r.it.done || r.past || (isToday && !r.isNow);      // today only the way to the next stop stands out
      const style = r.leg.mode === 'walk' ? { weight: 5, opacity: done ? 0.35 : 0.95 }
        : r.leg.mode === 'taxi' ? { weight: 4, opacity: done ? 0.3 : 0.85, dashArray: cached ? null : '2 8' }
        : { weight: 3, opacity: done ? 0.3 : 0.75, dashArray: '1 9' };
      if (!r.leg.plan) layers.route.addLayer(L.polyline(pts, { color: '#fff', weight: style.weight + 4, opacity: style.opacity * 0.9, lineCap: 'round', interactive: false }));
      if (!r.leg.plan) layers.route.addLayer(L.polyline(pts, { color, lineCap: 'round', lineJoin: 'round', interactive: false, ...style }));
    }
    const key = r.it.p;
    const label = seen.has(key) ? `${seen.get(key)}` : `${n}`;
    if (!seen.has(key)) seen.set(key, n);
    const cls = [r.it.f ? 'fixed' : '', r.it.done ? 'done' : '', r.it.uid === selUid ? 'sel' : '', r.p.approx ? 'approx' : ''].join(' ');
    marks.push({ r, n, label, color, cls, sel: r.it.uid === selUid }); prev = r.p;
  }
  void d; placeStops();
}
let marks = [], atMe = '';
// a stop right under the blue dot is drawn just above it, so both stay readable
function onMe(p) { return !!me && !!map && !!mode && map.project(disp(p.lat, p.lon), map.getZoom()).distanceTo(map.project(disp(me.lat, me.lon), map.getZoom())) < 22; }
const meKey = () => marks.filter((m) => onMe(m.r.p)).map((m) => m.n).join();
// stops closer than a marker's width share one marker with a count. Tapping it zooms in until they separate
function placeStops() {
  layers.stops.clearLayers(); if (!marks.length || !mode) return; atMe = meKey();
  const z = map.getZoom(), groups = [];
  for (const m of [...marks].sort((a, b) => b.sel - a.sel)) {
    const pt = map.project(disp(m.r.p.lat, m.r.p.lon), z);
    const g = groups.find((x) => x.list[0].r.it.p === m.r.it.p || (z < 18 && x.pt.distanceTo(pt) < 36)); if (g) g.list.push(m); else groups.push({ pt, list: [m] });
  }
  for (const { list } of groups) {
    const m = list[0], more = new Set(list.map((x) => x.r.it.p)).size - 1, open = () => openPlace(m.r.it.p, { date: selDate, uid: m.r.it.uid });
    const mk = L.marker(disp(m.r.p.lat, m.r.p.lon), { icon: markerIcon(m.label + (more ? `<span class="more">+${more}</span>` : ''), m.color, m.cls, onMe(m.r.p) ? 25 : 0), zIndexOffset: m.sel ? 1000 : m.n, title: more ? `${m.r.p.n} and ${more} more` : m.r.p.n });
    mk.on('click', more ? () => { if (visible > snaps().half) snapTo('half'); fitWgs(list.map((x) => x.r.p), true, 18); } : open);
    layers.stops.addLayer(mk);
  }
}
// opens on what matters: today the way to the next stop, other days the part of town with the stops. all: every stop, airports too
function fitDay(all) {
  if (over) { fitWgs(tripCities().filter((c) => c.c !== 'ist'), true, 11); return; }
  const isToday = selDate === todayStr(), rows = schedule(selDate, { fromNow: S.prefs.fromNow }).rows.filter((r) => !r.skipped);
  const i = isToday ? rows.findIndex((r) => r.isNow) : -1, live = rows[i];
  if (!all && live && me && km(me, live.p) < 60) { const to = live.here ? rows[i + 1] : live; fitWgs([me, live.p, ...(to && km(me, to.p) < 60 ? [to.p] : [])]); return; }
  const groups = dayGroups(rows); let pts = ((live && groups.find((g) => g.includes(live))) || groups.reduce((a, b) => (b.length > a.length ? b : a), groups[0] || [])).map((r) => r.p);
  if (!all && pts.length > 3) {
    const mid = (k) => pts.map((p) => p[k]).sort((a, b) => a - b)[pts.length >> 1], c = { lat: mid('lat'), lon: mid('lon') }, near = pts.filter((p) => km(p, c) < 9);
    if (near.length > 2) pts = near;
  }
  if (all && me && isToday && pts.length && km(me, pts[0]) < 60) pts.push(me);
  fitWgs(pts);
}
// the whole trip: one label per city, in the order of the days
function tripCities() {
  const out = [];
  for (const d of DATA.days) {
    if (d.city === 'buc') continue; const x = out.find((o) => o.c === d.city); if (x) { x.days.push(d.date); continue; }
    const ps = d.items.map((it) => P(it.p)).filter((p) => p.c === d.city && p.cat !== 'move'), q = ps.length ? ps : d.items.map((it) => P(it.p));
    out.push({ c: d.city, days: [d.date], lat: q.reduce((a, p) => a + p.lat, 0) / q.length, lon: q.reduce((a, p) => a + p.lon, 0) / q.length });
  }
  return out;
}
function drawTrip() {
  const cs = tripCities(), at_ = (c) => cs.find((x) => x.c === c), seq = DATA.days.flatMap((d) => d.items.map((it) => P(it.p).c)).filter((c, i, a) => c !== 'ist' && c !== 'buc' && c !== a[i - 1]), l = seq.map(at_).filter(Boolean).map((c) => disp(c.lat, c.lon));      // the way between the cities, flights left out
  layers.route.addLayer(L.polyline(l, { color: '#fff', weight: 7, opacity: 0.9, interactive: false })); layers.route.addLayer(L.polyline(l, { color: '#16191d', weight: 3, opacity: 0.75, interactive: false }));
  for (const c of cs) {
    const m = L.marker(disp(c.lat, c.lon), { icon: L.divIcon({ className: '', html: `<div class="city" style="--mc:${CITY[c.c].hex}">${CITY[c.c].name}</div>`, iconSize: [0, 0] }), title: CITY[c.c].name });
    m.on('click', () => selectDay(c.days[0], true)); layers.route.addLayer(m);
  }
}
function drawMe() {
  layers.me.clearLayers(); if (marks.length && atMe !== meKey()) placeStops();
  if (!me) return;
  const pos = disp(me.lat, me.lon);
  if (me.acc && me.acc < 2000) layers.me.addLayer(L.circle(pos, { radius: me.acc, color: '#2a7be4', weight: 1, opacity: 0.4, fillOpacity: 0.08, interactive: false }));
  layers.me.addLayer(L.marker(pos, { icon: L.divIcon({ className: '', html: `<div class="me">${heading != null ? `<div class="cone" style="--hd:${heading}deg"></div>` : ''}</div>`, iconSize: [18, 18], iconAnchor: [9, 9] }), zIndexOffset: 2000, interactive: false }));
}
function drawAll() { drawPins(); drawDay(); drawMe(); }

/* ---------------- location ---------------- */
let geoErr = '';
function startGeo() {
  if (!('geolocation' in navigator)) { geoErr = 'This browser gives no location'; return; }
  navigator.geolocation.watchPosition((pos) => {
    gps = { lat: pos.coords.latitude, lon: pos.coords.longitude, acc: pos.coords.accuracy, t: Date.now() };
    LS.set('tm.me', gps); geoErr = '';
    if (TEST?.kind === 'trip') return;
    const first = !me; me = gps;
    if (pos.coords.speed > 1 && pos.coords.heading != null) heading = Math.round(pos.coords.heading);
    drawMe(); if (NAV?.nav && !NAV.nav.done) { NAV.tick(); return; } newDay(); if (first) NAV?.refresh();
    if (follow) map.panTo(disp(me.lat, me.lon), { animate: true });
    if ((track(first) || first) && selDate === todayStr() && !over) { renderDay(); drawDay(); refineDay(selDate); }
  }, (e) => { geoErr = e.code === 1 ? 'Location is off for this app. Turn it on in the phone settings' : 'No location signal here. Times follow the plan'; }, { enableHighAccuracy: true, maximumAge: 1000, timeout: 30000 });
  const onOri = (e) => { if (e.alpha == null) return; const h = e.webkitCompassHeading ?? (360 - e.alpha); heading = Math.round(h); throttleMe(); };
  window.addEventListener('deviceorientationabsolute', onOri);
}
let meT = 0; function throttleMe() { const t = Date.now(); if (t - meT > 300) { meT = t; drawMe(); } }

// notice when we reach the next stop and when we leave it, so the plan moves on by itself
let trackT = 0, cand = null, noJump = '', out = null, dayNow = null;
// the app stayed open overnight: move on to the new day
function newDay() { const t = todayStr(); if (!dayNow || t === dayNow) return; const was = selDate === dayNow || !dayObj(dayNow); dayNow = t; if (was && dayObj(t) && !TEST) selectDay(t, true); else renderDays(); }
// The phone was in a pocket for a few stops: we stand at a later stop and the time of the earlier ones has passed, so they are behind us.
function catchUp(date, cold) {
  if (!me || noJump === date || (me.acc || 0) > 120) return;
  const rows = schedule(date, { fromNow: true }).rows.filter((r) => !r.skipped), i = rows.findIndex((r) => r.isNow), now = nowMin();
  if (i < 0) return;
  const plan = new Map(schedule(date, {}).rows.map((r) => [r.it.uid, r])), prev = rows[i - 1]?.p; let j = -1, best = 0.15;
  const again = cold ? rows.findIndex((r, k) => k > i && r.p === rows[i].p && plan.get(r.it.uid)?.start <= now + 5) : -1;      // back at a hotel we already used this morning
  if (rows[i].here || km(me, rows[i].p) < 0.15) { if (again < 0 || plan.get(rows[i].it.uid).end > now - 45) return; j = again; }
  else
  for (let k = i + 1; k < rows.length; k++) {
    const r = rows[k], q = plan.get(r.it.uid); if (!q || q.start > now + 90) break; if (q.end < now - 90 && plan.get(rows[k + 1]?.it.uid)?.end < now) continue;      // that was hours ago: we only pass it again
    const d = km(me, r.p); if (d < best && !(prev && km(prev, r.p) < 0.25 && q.start > now)) { best = d; j = k; }
    if (r.it.f && q.start > now) break;      // a booking that has not started cannot be behind us
  }
  if (j < 0 && cold) for (let k = i; k < rows.length - 1; k++) {      // hours in a pocket and not near any stop: trust the clock
    const r = rows[k], q = plan.get(r.it.uid); if (!q || q.end > now - 45 || r.it.bag || r.it.f || r.p.cat === 'move' || km(me, rows[k + 1].p) > 30) break; j = k + 1;
  }
  if (j < 0) { cand = null; return; }
  const gone = rows.slice(i, j).filter((r) => !r.it.done);
  if (gone.some((r) => plan.get(r.it.uid).end > now + (r.it.bag ? -20 : 5))) return;
  const uid = rows[j].it.uid;
  if (!cold) { if (cand?.uid !== uid) { cand = { uid, t: Date.now() }; return; } if (Date.now() - cand.t < 170e3) return; }      // not when we only walk past it
  cand = null; gone.forEach((r) => { r.it.done = true; }); save();
  toast(`${gone.length} earlier stop${gone.length > 1 ? 's' : ''} marked done`, () => { noJump = date; gone.forEach((r) => { delete r.it.done; }); save(); redraw(); });
}
function track(force) {
  if (!me || !S || (!force && Date.now() - trackT < 10e3)) return false; trackT = Date.now();
  const cold = Date.now() - LS.get('tm.seen', 0) > 10 * 60e3; LS.set('tm.seen', Date.now());
  const date = todayStr(); if (!S.days[date]) return false;
  catchUp(date, cold);
  const r = schedule(date, { fromNow: true }).rows.find((x) => x.isNow); if (!r) return false;
  const it = r.it, d = km(me, r.p), acc = Math.min(me.acc || 0, 100) / 1000;
  if (it.at == null) { if (d > (r.p.cat === 'move' ? 0.3 : 0.1) + acc) return false;
    const now = nowMin(), was = cold ? schedule(date, {}).rows.find((x) => x.it.uid === it.uid)?.start : null;      // opened late: the visit did not start just now
    it.at = was != null && was < now ? Math.max(was, now - (it.d || 0)) : now; }
  else { if (d < reach(it)) out = null; if (moving || acc >= 0.1 || d < reach(it)) return false;
    if (!TEST) { if (out?.uid !== it.uid) { out = { uid: it.uid, t: me.t }; return false; } if (me.t - out.t < 45e3) return false; }      // one wrong position is not leaving
    if (nowMin() - it.at >= 5) it.done = true; else delete it.at; save(); track(true); return true; }
  save(); return true;
}

/* ---------------- sheet ---------------- */
const sheet = () => $('#sheet');
let visible = 176, at = 'peek', topB = 122, dragging = false;
const wide = () => innerWidth >= 760;
function sheetH() { return sheet().offsetHeight; }
// half leaves at least 170 px of map between the bars and the panel
// peek shows exactly the first block of the day (what is next), whatever the text size
function snaps() {
  const H = sheetH(), half = Math.round(Math.min(H, Math.max(260, Math.min(innerHeight * 0.52, innerHeight - topB - 170)))), e = $('#pane-day:not([hidden]) .peek-end');
  const p = e ? e.getBoundingClientRect().bottom - sheet().getBoundingClientRect().top + $('#sheet-body').scrollTop + 14 : 176;
  return { peek: Math.round(Math.min(half, Math.max(120, p))), half, full: H };
}
// measure the bars and panels, so nothing depends on a guessed height (text size, screen size and safe areas differ per phone)
function layout() {
  const css = document.documentElement.style, cl = document.body.classList, bottom = (s) => Math.round($(s).getBoundingClientRect().bottom);
  const px = (k, v) => { v = `${v}px`; if (css.getPropertyValue(k) !== v) css.setProperty(k, v); };
  px('--day-b', bottom('.topbar')); const nav = cl.contains('naving'), rt = cl.contains('routing');
  topB = bottom(nav ? '#nv-top' : rt ? '#rt-top' : '#top'); px('--top-b', topB);
  const peek = Math.min(visible, snaps().half); px('--peek', peek); px('--low', nav ? $('#nv-bot').offsetHeight : rt ? $('#rt').offsetHeight : peek);
  const top = bottom('#top'), gap = innerHeight - peek - top;
  cl.toggle('sheet-full', innerHeight - visible < top + 4); cl.toggle('tight', !wide() && gap < 128); cl.toggle('shut', !wide() && !nav && !rt && gap < 28);
}
function relayout() { layout(); if (!dragging) setVisible(snaps()[at], visible === snaps()[at]); }
function setVisible(v, animate = true) {
  const H = sheetH(); visible = Math.max(96, Math.min(H, v));
  sheet().classList.toggle('dragging', !animate);
  sheet().style.transform = `translateY(${H - visible}px)`; $('#sheet-body').style.paddingBottom = `${Math.round(H - visible) + 28}px`;      // the end of the list stays reachable at any height
  layout();
}
function snapTo(name) { at = name; if (name === 'peek') $('#sheet-body').scrollTop = 0; setVisible(snaps()[name]); }
function initSheet() {
  let y0 = 0, v0 = 0, t0 = 0;
  const start = (e) => { dragging = true; y0 = e.clientY; v0 = visible; t0 = performance.now(); sheet().classList.add('dragging'); e.target.setPointerCapture?.(e.pointerId); };
  const move = (e) => { if (!dragging) return; setVisible(v0 + (y0 - e.clientY), false); };
  const end = (e) => {
    if (!dragging) return; dragging = false; sheet().classList.remove('dragging');
    const dy = y0 - e.clientY, vel = dy / Math.max(1, performance.now() - t0);
    const s = snaps(); const order = [s.peek, s.half, s.full];
    let target;
    if (Math.abs(dy) < 6) return setVisible(v0);
    if (vel > 0.5) target = order.find((x) => x > v0 + 10) ?? s.full;
    else if (vel < -0.5) target = [...order].reverse().find((x) => x < v0 - 10) ?? s.peek;
    else target = order.reduce((a, b) => (Math.abs(b - visible) < Math.abs(a - visible) ? b : a));
    at = Object.keys(s).find((k) => s[k] === target) || 'half'; if (at === 'peek') $('#sheet-body').scrollTop = 0; setVisible(target);
  };
  for (const el of [$('#grip'), $('.tabs')]) { el.addEventListener('pointerdown', start); }
  window.addEventListener('pointermove', move); window.addEventListener('pointerup', end); window.addEventListener('pointercancel', end);
  window.addEventListener('resize', relayout); const ro = new ResizeObserver(relayout); for (const s of ['.topbar', '#top', '#rt-top', '#rt', '#nv-top', '#nv-bot']) ro.observe($(s));
  sheet().addEventListener('focusin', (e) => { if (e.target.matches('input[type="search"], input[type="text"], input:not([type]), textarea')) snapTo('full'); });   // the keyboard takes half the screen
  relayout();
}
function showTab(name) {
  for (const b of $$('.tabs button')) b.setAttribute('aria-selected', String(b.dataset.tab === name));
  for (const p of $$('.pane')) p.hidden = p.id !== `pane-${name}`;
  if (name === 'places') renderPlaces();
  if (name === 'wallet') renderWallet();
  if (name === 'ask') renderAsk();
  if (name === 'guide') renderGuides();
  if (visible < snaps().half - 10) snapTo('half');
  if (name === 'ask') snapTo('full');
}

/* ---------------- toast ---------------- */
let updAsked = false; let toastT;
function toast(msg, undo) {
  const t = $('#toast'), hide = () => t.classList.remove('show', 'undo'); t.textContent = msg; clearTimeout(toastT);
  if (undo) { const b = document.createElement('button'); b.textContent = 'Undo'; b.onclick = () => { hide(); undo(); }; t.append(b); }
  t.classList.add('show'); t.classList.toggle('undo', !!undo); toastT = setTimeout(hide, undo ? 7000 : 2600);
}

/* ---------------- days bar ---------------- */
function renderDays() {
  const el = $('#days'); const today = todayStr();
  el.innerHTML = `<button class="trip-chip" role="tab" aria-selected="${over}" id="trip-chip"><svg><use href="#i-route"/></svg><span>Trip</span></button>` + DATA.days.map((d) => {
    const dt = new Date(d.date + 'T12:00:00');
    return `<button class="day-chip ${d.date === today ? 'today' : ''}" role="tab" aria-selected="${!over && d.date === selDate}" data-date="${d.date}" style="--chip:${CITY[d.city].color}" aria-label="${dateLabel(d.date)}, ${CITY[d.city].name}">
      <span class="wd">${d.city === 'buc' ? 'Test' : dt.toLocaleDateString('en-GB', { weekday: 'short' })}</span><span class="dn">${dt.getDate()}</span><span class="cd"></span></button>`;
  }).join('');
  for (const b of $$('.day-chip', el)) b.onclick = () => { looked = true; selectDay(b.dataset.date, true); };
  $('#trip-chip').onclick = showTrip;
  if (over) el.scrollLeft = 0; else $(`.day-chip[aria-selected="true"]`, el)?.scrollIntoView({ inline: 'center', block: 'nearest' });
}
function selectDay(date, fit) {
  if (date !== selDate || over) showPast = false; over = false; whole = false; selDate = date; selUid = null; $('#sheet-body').scrollTop = 0;
  document.documentElement.style.setProperty('--accent', CITY[dayObj(date).city].color); document.documentElement.style.removeProperty('--on');
  renderDays(); renderDay(); drawPins(); drawDay();
  showTab('day');
  if (fit) setTimeout(fitDay, 360);
  refineDay(date);
}

function showTrip() {
  over = true; whole = false; $('#sheet-body').scrollTop = 0; document.documentElement.style.setProperty('--accent', 'var(--text)'); document.documentElement.style.setProperty('--on', 'var(--bg)');
  renderDays(); renderDay(); drawPins(); drawDay(); showTab('day'); setTimeout(fitDay, 360);
}

/* ---------------- trip pane: every day on one line ---------------- */
function tripHtml() {
  const t = todayStr(), days = DATA.days.filter((d) => d.city !== 'buc'), first = days[0].date, last = days[days.length - 1].date;
  const gap = Math.round((new Date(`${first}T12:00`) - new Date(`${t}T12:00`)) / 864e5), idx = days.findIndex((d) => d.date === t);
  const head = gap > 0 ? `${gap} day${gap > 1 ? 's' : ''} to go` : idx >= 0 ? `Day ${idx + 1} of ${days.length}` : 'Trip finished';
  const open = (DATA.todo || []).filter((x) => !S.todo?.[x.id]).sort((a, b) => a.by.localeCompare(b.by)), todo = open.filter((x) => x.g !== 'app'), napp = open.length - todo.length;
  let html = `<div class="peek-end"><div class="day-head"><div><h2>${head}</h2><div class="sub">${dateLabel(first)} to ${dateLabel(last)}. Tap a day to open it</div></div></div>
    ${todo.length && t <= last ? `<button class="todo-next" id="b-todo"><span><b>${todo.length} thing${todo.length > 1 ? 's' : ''} still to do${napp ? `, ${napp} app${napp > 1 ? 's' : ''} to install` : ''}</b><small>${todo[0].by < t ? 'Overdue' : `By ${dateLabel(todo[0].by)}`}: ${esc(todo[0].x)}</small></span><svg><use href="#i-down"/></svg></button>` : ''}</div>`;
  if (gap > 0 && !TEST) html += '<button class="btn small" id="b-test">Try the app before you go</button>';
  html += '<div class="trip">'; let city = null;
  days.forEach((d, i) => {
    const c = CITY[d.city], rows = schedule(d.date, {}).rows.filter((r) => !r.skipped);
    if (d.city !== city) { html += `<div class="t-city" style="--c:${c.color}"><span></span><i></i><b>${c.name}</b></div>`; city = d.city; }
    const fixed = rows.filter((r) => r.it.f && r.it.t), main = fixed.filter((r) => r.p.cat !== 'move' && r.p.cat !== 'stay'), keys = (main.length ? main : fixed.slice(-1)).slice(0, 3);
    const bed = rows[rows.length - 1]?.p;
    html += `<button class="t-day ${d.date === t ? 'today' : ''} ${d.date < t ? 'gone' : ''} ${i === days.length - 1 ? 'last' : ''}" data-date="${d.date}" style="--c:${c.color}"><span class="dt"><small>${new Date(`${d.date}T12:00`).toLocaleDateString('en-GB', { weekday: 'short' })}</small>${+d.date.slice(8)}</span><i></i><span class="tx"><span class="n">${esc(d.title)}</span>${keys.map((r) => `<span class="k"><b>${r.it.t}</b>${esc(r.p.n)}</span>`).join('')}${bed?.cat === 'stay' ? `<span class="bed">Night at ${esc(bed.n)}</span>` : ''}</span></button>`;
  });
  return `${html}</div>`;
}
function renderTrip(el) {
  el.innerHTML = tripHtml();
  for (const b of $$('.t-day', el)) b.onclick = () => { looked = true; selectDay(b.dataset.date, true); };
  if ($('#b-test')) $('#b-test').onclick = () => openTest();
  if ($('#b-todo')) $('#b-todo').onclick = () => { showTab('wallet'); snapTo('full'); $('#w-todo')?.scrollIntoView({ block: 'start' }); };
  if (at === 'peek') relayout();
}

/* ---------------- day pane ---------------- */
function goUrl(p, legMode) {
  if (inMainland(p.lat, p.lon) || p.c === 'gz' || p.c === 'sz') {
    if (p.approx && p.zh) return `https://uri.amap.com/search?keyword=${encodeURIComponent(p.zh.split('（')[0])}&city=${encodeURIComponent(CITY[p.c].amap)}&src=tripline&callnative=1`;
    const m = legMode === 'walk' ? 'walk' : legMode === 'taxi' ? 'car' : 'bus';
    return `https://uri.amap.com/navigation?to=${p.lon},${p.lat},${encodeURIComponent(p.zh ? p.zh.split('（')[0] : p.n)}&mode=${m}&policy=1&src=tripline&coordinate=wgs84&callnative=1`;
  }
  const tm = legMode === 'walk' ? 'walking' : legMode === 'taxi' ? 'driving' : 'transit';
  const dest = p.approx ? encodeURIComponent(`${p.n}, ${CITY[p.c].name}`) : `${p.lat},${p.lon}`;
  return `https://www.google.com/maps/dir/?api=1&destination=${dest}&travelmode=${tm}`;
}
// larger phone text needs a wider time column, or the times run into the route line
function fitTimes(el) {
  el.style.setProperty('--tcol', '48px'); const w = Math.max(...$$('.stop .time, .now-row > span:first-child', el).map((x) => x.scrollWidth), 0);
  if (w > 48) el.style.setProperty('--tcol', `${w + 6}px`);
}
const about = (m) => fmtT(Math.round(m / 5) * 5);      // an estimate is not exact to the minute
const icon = (n) => `<svg><use href="#${n}"/></svg>`;
const list = (a) => (a.length < 2 ? a.join('') : `${a.slice(0, -1).join(', ')} and ${a[a.length - 1]}`);
const legText = (l) => (l.plan ? `${fmtMin(l.min)} ${l.plan.rides.map(pill).join('')}` : l.scheduled ? `${(MODE[l.mode] || MODE.transit).label}${l.mode !== 'flight' ? `, ${fmtKm(l.km)}` : ''}` : `${fmtMin(l.min)} ${(MODE[l.mode] || MODE.transit).label}, ${fmtKm(l.km)}`);
// ferry, train or flight we travel to ourselves
const isDeparture = (r) => r.it.f && r.it.t && r.p.cat === 'move' && !['train', 'ferry', 'flight'].includes(r.it.via);
// the next departure: when to leave from where we are now, going straight there (only bags are picked up on the way)
let snooze = null;
function departure(rows) {
  if (!me) return null;
  const i = rows.findIndex((r) => r.isNow), j = i < 0 ? -1 : rows.findIndex((r, k) => k >= i && isDeparture(r)); if (j < 0) return null;
  const r = rows[j], now = nowMin(), be = tmin(r.it.by || r.it.t) + (now >= 1440 ? 1440 : 0); if (be - now > 480 || km(me, r.p) < 0.35) return null;
  const via = rows.slice(i, j).filter((x) => x.it.bag && !x.it.done); let at = me, min = 0, first = null;
  for (const x of [...via, r]) { const k = km(at, x.p), leg = k < 0.05 ? { mode: 'walk', min: 0, km: 0 } : estimateLeg(at, x.p, k <= 1 ? 'walk' : x.it.via, x.p.c); if (leg.min == null) return null; first = first || { ...x, leg }; min += leg.min + (x === r ? 0 : x.it.d || 0); at = x.p; }
  return { r, first, be, min, left: Math.round(be - now - min), bags: via.length > 0, between: rows.slice(i, j).filter((x) => !via.includes(x) && !x.here) };
}
const tone = (left) => (left < 10 ? 'bad' : left < 30 ? 'warn' : 'ok');
const toBuy = (w) => w.buy && !S.todo?.[w.buy];
function stripHtml(d) {
  const no = (d.r.it.dep || '').split(' ').pop(), nt = DATA.wallet.some((w) => toBuy(w) && w.when.includes(no));
  const t = d.left < 2 ? 'Leave now' : `Leave by ${fmtT(d.be - d.min)}`, u = d.left < 0 ? `${fmtMin(-d.left)} late` : d.left < 2 ? '' : `${fmtMin(d.left)} left`;
  return `<button class="strip ${tone(d.left)}" id="nx-dep"><span><b>${esc(d.r.it.dep || d.r.p.n)}</b><small>${nt ? 'Ticket not issued yet. ' : ''}Be there ${fmtT(d.be)}${d.bags ? ', bags first' : ''}</small></span><span class="st-r"><strong>${t}</strong>${u ? `<small>${u}</small>` : ''}</span></button>`;
}
// what to do right now: where to go, when to leave, how long it takes, and whether the next booking is safe
const goBtn = (mode, id, label) => `<button class="btn accent" id="${id}">${icon(mode === 'taxi' ? 'i-car' : 'i-nav')}${mode === 'taxi' ? 'Taxi card' : label}</button>`;
function nextHtml(rows, warn = '') {
  const i = rows.findIndex((r) => r.isNow), r = rows[i];
  if (!r) return '<div class="next peek-end"><div class="nx-n">That was the last stop today</div></div>' + warn;
  const dep = departure(rows), strip = dep ? stripHtml(dep) : '';
  if (dep && dep.left < 10 && dep.first.it.uid !== r.it.uid && snooze !== dep.r.it.uid) {      // nothing else matters now
    const l = dep.first.leg;
    return `<div class="next peek-end">${strip}<button class="nx-n" data-open="${dep.first.it.uid}">${esc(dep.first.p.n)}</button>
      <div class="nx-s">${icon((MODE[l.mode] || MODE.transit).icon)}${legText(l)}${dep.bags ? `, then ${esc(dep.r.p.n)}` : ''}</div>${dep.left < -5 && dep.r.it.plan ? `<div class="nx-b">${esc(dep.r.it.plan)}</div>` : ''}
      <div class="nx-a">${goBtn(l.mode, 'nx-now', 'Take me there')}<button class="btn" id="nx-stay">One more stop</button></div></div>${warn}`;
  }
  const to = rows[i + 1], b = rows.slice(i + 1).find((x) => x.it.f && x.it.t), spare = b ? Math.round(b.wait) : 0;
  const safe = b && b.late < LATE && !b.leg?.scheduled && b.it.uid !== dep?.r.it.uid ? `<div class="nx-b ${spare > 4 ? '' : 'close'}">${r.here && b === to ? 'Then ' : ''}${esc(b.p.n)} at ${b.it.t}${spare > 4 ? `, ${fmtMin(spare)} to spare` : ', no time to spare'}</div>` : '';
  if (r.here) {
    const go = to && !to.leg?.scheduled;
    return `<div class="next peek-end">${strip}${warn}<div class="nx-k">You are here</div><button class="nx-n" data-open="${r.it.uid}">${esc(r.p.n)}</button>
      <div class="nx-s">${r.it.f && r.start > nowMin() ? `${esc(r.it.x && r.it.x.length < 32 ? r.it.x : 'Starts')} at ${r.it.t}. ` : !r.it.d && r.start > nowMin() + 5 ? `The day starts at ${fmtT(r.start)}. ` : !r.it.d ? '' : r.end <= nowMin() ? 'Time to move on. ' : `Until about ${about(r.end)}. `}${!to ? 'Last stop today' : to === b && safe ? '' : `Then ${esc(to.p.n)}`}</div>${safe}
      ${to ? `<div class="nx-a">${go ? goBtn('', 'nx-on', 'Go to the next stop') : '<button class="btn accent" id="nx-on">Done here</button>'}</div>` : ''}</div>`;
  }
  const l = r.leg, t = tmin(r.it.t), leave = r.it.f && r.wait > 2 && l?.min != null ? r.arrive + r.wait - l.min : null;
  const how = !l ? '' : l.scheduled ? `By ${(MODE[l.mode] || MODE.transit).label}` : l.min < 1 ? 'You are almost there' : `${icon((MODE[l.mode] || MODE.transit).icon)}${legText(l)}`;
  return `<div class="next peek-end">${strip}${warn}<div class="nx-k">${r.it.f ? `Next, at ${r.it.t}` : 'Next'}</div><button class="nx-n" data-open="${r.it.uid}">${esc(r.p.n)}</button>
    <div class="nx-s">${how}</div><div class="nx-s"><b>${leave != null ? `${dep?.r.it.uid === r.it.uid ? 'Best to leave at' : 'Leave by'} ${fmtT(leave)}` : `There about ${about(r.arrive ?? t)}`}</b></div>${r.it.f ? '' : safe}
    <div class="nx-a">${l?.scheduled ? '<button class="btn accent" id="nx-tk">Open tickets</button>' : goBtn(l?.mode, 'nx-go', 'Take me there')}<button class="btn" id="nx-done">Done</button></div></div>`;
}
// free time before the next booking: places of the trip that really fit, with the way there and back
function freeHtml(rows) {
  const i = rows.findIndex((r) => r.isNow), r = rows[i], b = r && rows.slice(i + (r.here ? 1 : 0)).find((x) => x.it.f && x.it.t), now = nowMin(); if (!b || !me) return '';
  const gap = Math.round(b.wait - Math.max(0, b.late)); if (now < 420 || now > 1410 || gap < 45 || b.start - now > 600) return '';
  const base = r.here ? r.p : me, inDay = new Set(rows.map((x) => x.it.p)), used = new Set(DATA.days.flatMap((d) => (S.days[d.date] || []).filter((x) => !off(x)).map((x) => x.p)));
  const parked = new Map((S.days[selDate] || []).filter((x) => off(x) && !x.done).map((x) => [x.p, x])), day = selDate, list = [];
  for (const [id, p] of Object.entries(allPlaces())) {
    if (inDay.has(id) || (used.has(id) && !parked.has(id)) || !['eat', 'drink', 'see', 'relax'].includes(p.cat) || (p.tags || []).includes('booked') || km(base, p) > 4) continue;
    const d = parked.get(id)?.d || (p.cat === 'see' ? 30 : 45), a = estimateLeg(base, p, km(base, p) <= 1.2 ? 'walk' : null, p.c), c = estimateLeg(p, b.p, km(p, b.p) <= 1.2 ? 'walk' : null, b.p.c), from = Math.max(now, r.here ? r.end : now) + (a.min || 0);
    if ((a.min || 0) > 25 || (a.min || 0) + d + (c.min || 0) > gap - 5 || (tmin(p.open) != null && from < tmin(p.open)) || shutNote(p, day, from, from + d)) continue;
    list.push({ id, p, a, d, back: from + d + (c.min || 0), w: (a.min || 0) + (c.min || 0) - (parked.has(id) ? 15 : 0) });
  }
  if (!list.length) return '';
  return `<div class="free"><h3>${fmtMin(gap)} free before ${esc(b.p.n)}</h3>${list.sort((x, y) => x.w - y.w).slice(0, 3).map((x) => `<div class="mrow"><button class="mb" data-place="${esc(x.id)}"><span class="n">${esc(x.p.n)}</span><span class="s">${CAT[x.p.cat]}, ${fmtMin(x.a.min || 0)} ${(MODE[x.a.mode] || MODE.transit).label}. ${fmtMin(x.d)} there, at ${esc(b.p.n)} by ${about(x.back)}</span></button><button class="btn small" data-free="${esc(x.id)}" data-d="${x.d}" aria-label="Add ${esc(x.p.n)}">Add</button></div>`).join('')}</div>`;
}
function fitHtml(late, isToday) {
  const a = fitAdvice(selDate), r = late[0];
  const what = `<b>${isToday ? `Running late for ${esc(r.p.n)}` : 'This day is too full'}</b><span>You would reach ${isToday ? 'it' : esc(r.p.n)} at ${fmtT(r.arrive)}. The plan needs you there by ${r.it.by || r.it.t}.</span>`;
  const how = a.names.length ? `<span>${a.ok ? `Leave out ${esc(list(a.names))} and you are on time.` : `Leaving out ${esc(list(a.names))} helps, but it is still late.`}</span><button class="btn small accent" id="b-fit">Leave ${a.names.length > 1 ? 'them' : 'it'} out</button>`
    : `<span>${isToday ? 'Go straight there, and call ahead if you can.' : 'Shorten a stop before it, or change its time.'}</span>${r.p.tel ? `<a class="btn small" href="tel:${esc(r.p.tel.replace(/[^+\d]/g, ''))}">${icon('i-phone')}Call</a>` : ''}`;
  return `<div class="warnbar">${what}${how}</div>`;
}
const redraw = () => { renderDay(); drawDay(); if (!over) refineDay(selDate); };
function renderDay() {
  const el = $('#pane-day'); if (over) { renderTrip(el); return; } const d = dayObj(selDate), isToday = selDate === todayStr();
  let late = schedule(selDate, { fromNow: S.prefs.fromNow }).rows.filter((r) => !r.skipped && !r.past && r.late >= LATE);
  const warn = late.length ? fitHtml(late, isToday) : '', { rows } = schedule(selDate, { fromNow: S.prefs.fromNow });
  const act = rows.filter((r) => !r.skipped), parked = rows.filter((r) => r.skipped), nowI = act.findIndex((r) => r.isNow);
  const walkKm = act.reduce((s, r) => s + (r.leg?.mode === 'walk' ? r.leg.km : 0), 0), keys = act.filter((r, i) => i && r.it.f && r.it.t);
  const head = `<div class="day-head"><div><h2>${esc(d.title)}</h2><div class="sub">${dateLabel(selDate)}, ${CITY[d.city].name}. ${act.length} stops, ${fmtKm(walkKm)} on foot</div></div><button class="btn small" id="b-edit">Change</button></div>`;
  const live = isToday ? schedule(selDate, { fromNow: true }).rows.filter((r) => !r.skipped) : null, dep = live && departure(live);
  const news = S.news?.[selDate] ? `<div class="warnbar news"><b>There is a newer plan for this day</b><span>You changed this day, so your version was kept. Booked times are already corrected.</span><button class="btn small accent" id="b-new">Use the new plan</button><button class="btn small" id="b-mine">Keep mine</button></div>` : '';
  let html = isToday ? `${nextHtml(live, dep && dep.left < 0 && late[0]?.it.uid === dep.r.it.uid && !fitAdvice(selDate).names.length ? '' : warn)}${news}${late.length ? '' : freeHtml(live)}${head}`
    : `<div class="peek-end">${head}${keys.length ? `<div class="keys"><span class="kh">Be on time</span>${keys.map((r) => `<span><b>${r.it.t}</b>${esc(r.p.n)}</span>`).join('')}</div>` : ''}</div>${news}${warn}`;
  html += `<div class="line ${selDate > todayStr() ? 'plan' : ''}">`; let part = '';
  const hide = isToday && !showPast && nowI > 0 ? nowI : 0;
  if (isToday && nowI > 0) html += `<button class="behind" id="b-past" aria-expanded="${showPast}">${showPast ? 'Hide' : 'Show'} ${nowI} earlier stop${nowI > 1 ? 's' : ''}</button>`;
  act.forEach((r, i) => {
    if (i < hide) return;
    const h = r.start < 1440 ? Math.floor(r.start / 60) : 24, p = h < 12 ? 'Morning' : h < 18 ? 'Afternoon' : 'Evening', here = r.isNow && r.fromMe;
    if (p !== part) { html += `<div class="part"><span>${p}</span></div>`; part = p; }
    if (here) html += `<div class="now-row"><span>${fmtT(nowMin())}</span><span class="rail"><span></span></span><span>You are here</span></div>`;
    if (r.leg && (r.leg.km > 0.03 || r.leg.scheduled) && !(i === hide && !here)) html += legHtml(r);
    html += stopHtml(r, i + 1, i === act.length - 1);
  });
  html += '</div>';
  if (parked.length) html += `<div class="maybe"><h3>If there's time</h3>${parked.map((r) => `<div class="mrow"><button class="mb" data-uid="${r.it.uid}"><span class="n">${esc(r.p.n)}</span><span class="s">${[r.it.d ? fmtMin(r.it.d) : '', r.it.x ? esc(r.it.x) : esc((r.p.note || '').split('. ')[0].slice(0, 70))].filter(Boolean).join(', ')}</span></button><button class="btn small" data-add="${r.it.uid}" aria-label="Add ${esc(r.p.n)} to the day">Add</button></div>`).join('')}</div>`;
  el.innerHTML = html; fitTimes(el); if (at === 'peek' && !dragging) relayout();
  const item = (uid) => S.days[selDate].find((x) => x.uid === uid), openStop = (uid) => { const it = item(uid); selUid = it.uid; drawDay(); openPlace(it.p, { date: selDate, uid: it.uid }); };
  $('#b-edit').onclick = openEdit;
  if ($('#b-past')) $('#b-past').onclick = () => { showPast = !showPast; renderDay(); };
  if ($('#b-new')) { $('#b-new').onclick = () => { const was = S.days[selDate], d = selDate; S.days[d] = carryTicks(was, freshState().days[d]); delete S.news[d]; save(); redraw(); toast('New plan loaded', () => { S.days[d] = was; S.news = { ...S.news, [d]: 1 }; save(); redraw(); }); }; $('#b-mine').onclick = () => { delete S.news[selDate]; save(); redraw(); }; }
  if ($('#b-fit')) $('#b-fit').onclick = () => { const ch = makeFit(selDate); if (ch.length) toast(`Moved to If there's time: ${list(ch)}`); redraw(); };
  const goTo = (r) => { if (r?.leg?.mode === 'taxi') openDriver(r.p, r); else if (r) openLeg(selDate, r.it.uid, true); };
  if ($('#nx-go')) $('#nx-go').onclick = () => goTo(live.find((x) => x.isNow));
  if ($('#nx-stay')) $('#nx-stay').onclick = () => { snooze = dep.r.it.uid; renderDay(); };
  if ($('#nx-now')) $('#nx-now').onclick = () => {      // straight to the departure: what lies between goes to If there's time
    const cut = dep.between, now = live.find((x) => x.isNow && x.here), t = dep.first, gone = now && now.it.uid !== t.it.uid && !now.it.bag ? now.it : null;
    cut.forEach((x) => { x.it.skip = true; }); if (gone) gone.done = true; save(); redraw();
    if (cut.length) toast(`Left out ${cut.length} stop${cut.length > 1 ? 's' : ''}`, () => { cut.forEach((x) => { delete x.it.skip; }); save(); redraw(); });
    if (t.leg.mode === 'taxi') openDriver(t.p, { ...t, from: me }); else directionsTo(t.p, true);
  };
  if ($('#nx-dep')) $('#nx-dep').onclick = () => { const x = dep.r; openPlace(x.it.p, { date: selDate, uid: x.it.uid }); };
  for (const b of $$('[data-place]', el)) b.onclick = () => openPlace(b.dataset.place);
  for (const b of $$('[data-free]', el)) b.onclick = () => {
    const id = b.dataset.free, a = S.days[selDate], old = a.find((x) => x.p === id && off(x)); if (old) addBack(selDate, old.uid);
    else { const it = { p: id, d: +b.dataset.d, uid: newUid() }, cur = live.find((x) => x.isNow), k = a.indexOf(cur.it) + (cur.here ? 1 : 0); a.splice(k, 0, it); save(); }
    redraw(); toast(`${P(id).n} is in the plan`);
  };
  if ($('#nx-tk')) $('#nx-tk').onclick = () => showTab('wallet');
  const finish = () => { const r = schedule(selDate, { fromNow: true }).rows.find((x) => x.isNow); if (r) { r.it.done = true; save(); } redraw(); return schedule(selDate, { fromNow: true }).rows.find((x) => x.isNow); };
  if ($('#nx-done')) $('#nx-done').onclick = () => { const it = live.find((x) => x.isNow)?.it; finish(); if (it) toast(`${P(it.p).n} is done`, () => { delete it.done; save(); redraw(); }); };
  if ($('#nx-on')) $('#nx-on').onclick = () => { const n = finish(); if (n?.leg && !n.leg.scheduled && n.leg.km > 0.03) goTo(n); };
  for (const b of $$('[data-open]', el)) b.onclick = () => openStop(b.dataset.open);
  for (const b of $$('.stop .body, .mrow .mb', el)) b.onclick = () => openStop(b.dataset.uid);
  for (const b of $$('[data-add]', el)) b.onclick = () => { const n = P(item(b.dataset.add).p).n; addBack(selDate, b.dataset.add); redraw(); toast(`${n} is in the plan`); };
  for (const b of $$('.leg .info', el)) b.onclick = () => openLeg(selDate, b.dataset.leg);
  for (const b of $$('.stop .chk', el)) b.onclick = () => { const it = item(b.dataset.uid); it.done = !it.done; if (!it.done) { delete it.done; delete it.at; } save(); redraw(); };
}
function openEdit() {
  const isToday = selDate === todayStr(), row = (id, t, sub) => `<button class="erow" id="${id}"><b>${t}</b><small>${sub}</small></button>`;
  openCard(`<h3>Change ${dateLabel(selDate)}</h3><div class="erows">
    ${row('b-opt', 'Find the quickest order', 'Bookings keep their times')}
    ${row('b-add', 'Add a place', 'From your saved places')}
    ${isToday ? row('b-now', S.prefs.fromNow ? 'Show the planned times' : 'Show live times', S.prefs.fromNow ? 'Times now follow where you are' : 'Times now follow the original plan') : ''}
    ${row('b-reset', 'Go back to the original plan', 'Undoes your changes to this day')}</div><p class="hint">To move, shorten or leave out one stop, tap it in the list.</p>`);
  $('#b-opt').onclick = () => { closeCard(); const r = optimizeDay(selDate, { fromNow: S.prefs.fromNow }); toast(r.changed ? `New order saves about ${r.saved} min` : 'Already the best order'); redraw(); };
  $('#b-add').onclick = () => { closeCard(); showTab('places'); };
  if ($('#b-now')) $('#b-now').onclick = () => { closeCard(); S.prefs.fromNow = !S.prefs.fromNow; save(); redraw(); };
  $('#b-reset').onclick = () => { if (!confirm('Go back to the original plan for this day?')) return; closeCard(); S.days[selDate] = freshState().days[selDate] || S.days[selDate]; save(); redraw(); };
}
function stopHtml(r, n, last) {
  const it = r.it, p = r.p, meta = [];
  const cls = ['stop', it.f ? 'fixed' : '', it.done ? 'done' : '', r.past ? 'past' : '', r.isNow ? 'cur' : '', last ? 'last' : ''].join(' ');
  if (r.late >= LATE && !r.past) meta.push(`<span class="late">Planned for ${it.t}, ${fmtMin(r.late)} too late</span>`);
  else if (it.f && r.wait > 9 && !it.done && !r.past && !r.leg?.scheduled) meta.push(`<span class="wait">${fmtMin(r.wait)} free before this</span>`);
  if (r.shut && !it.done && !r.past) meta.push(`<span class="${r.shut.bad ? 'late' : 'soon'}">${r.shut.t}</span>`);
  if (it.x) meta.push(esc(it.x));
  return `<div class="${cls}"><span class="time">${r.past ? it.t || '' : it.f && r.late < LATE ? fmtT(r.start) : about(r.start)}<small>${it.d ? fmtMin(it.d) : ''}</small></span><span class="rail"><span class="dot">${n}</span></span>
    <button class="body" data-uid="${it.uid}"><span class="name">${esc(p.n)}${it.f ? icon('i-lock') : ''}</span>${meta.map((m) => `<span class="meta">${m}</span>`).join('')}</button>
    <button class="chk" data-uid="${it.uid}" aria-pressed="${!!it.done}" aria-label="${it.done ? 'Mark not done' : 'Mark done'}: ${esc(p.n)}">${icon('i-check')}</button></div>`;
}
function legHtml(r) {
  const l = r.leg, m = MODE[l.mode] || MODE.transit;
  return `<div class="leg ${l.mode === 'walk' ? 'walk' : ''}"><span></span><span class="rail"></span><button class="info" data-leg="${r.it.uid}" aria-label="Directions to ${esc(r.p.n)}">${icon(m.icon)}<span>${legText(l)}</span><svg class="chev"><use href="#i-down"/></svg></button></div>`;
}

/* ---------------- place card ---------------- */
// Android back button: closes what is on top instead of leaving the app
function guard() { if (!history.state?.ui) history.pushState({ ui: 1 }, ''); }
window.addEventListener('popstate', () => {
  if (!S) return; const open = () => NAV?.nav || !$('#search').hidden || !$('#driver').hidden || !$('#detail').hidden || NAV?.route;
  if (!$('#driver').hidden) hideBig(); else if (!$('#search').hidden) closeSearch(); else if (NAV?.nav) NAV.end(); else if (!$('#detail').hidden) closeCard(); else if (NAV?.route) NAV.close();
  if (open()) guard();
});
function openCard(html) { guard(); const c = $('#detail'); c.innerHTML = `<div class="grab"></div>${html}`; c.hidden = false; $('#overlay').hidden = false; c.scrollTop = 0; }
function closeCard() { $('#detail').hidden = true; $('#overlay').hidden = true; layers.temp && 0; }
function openPlace(id, ctx) {
  const p = P(id); if (!p) return;
  const it = ctx ? S.days[ctx.date].find((x) => x.uid === ctx.uid) : null;
  const dist = me ? km(me, p) : null;
  const est = me ? estimateLeg(me, p, null, p.c) : null;
  const tags = [`<span class="tag c" style="background:${CITY[p.c].hex}">${placeCity(p)}</span>`, `<span class="tag">${esc(p.kind || CAT[p.cat] || p.cat)}</span>`, ...(p.tags || []).map((t) => `<span class="tag">${esc({ spooky: 'Spooky', view: 'View', beer: 'Craft beer', bib: 'Bib Gourmand', michelin: 'Michelin', booked: 'Booked' }[t] || t)}</span>`)];
  if (p.approx) tags.push('<span class="tag">Approximate pin</span>');
  const kv = [];
  if (p.book) kv.push(`<div><span>Booking</span>${esc(p.book)}</div>`);
  if (p.addr) kv.push(`<div><span>Address</span>${esc(p.addr)}</div>`);
  if (p.open || p.close || p.off != null) kv.push(`<div><span>Hours</span>${[p.open && p.close ? `${p.open} to ${p.close}` : p.open ? `Opens ${p.open}` : p.close ? `Closes ${p.close}` : '', p.off != null ? `Closed on ${DAYS[p.off]}` : ''].filter(Boolean).join('. ')}</div>`);
  if (p.pick) kv.push(`<div><span>Taxi pickup</span>${esc(p.pick)}</div>`);
  if (it?.x) kv.push(`<div><span>Plan note</span>${esc(it.x)}</div>`);
  let html = `<h3>${esc(p.n)}</h3>${p.zh && p.zh !== p.n ? `<div class="zhname zh">${esc(p.zh)}</div>` : ''}<div class="tagrow">${tags.join('')}</div>
    ${p.note ? `<p>${esc(p.note)}</p>` : ''}<div class="kv">${kv.join('')}</div>
    ${dist != null && dist < 120 ? `<div class="route-box" id="rb">From you: ${fmtKm(dist)}${est?.min ? `, about ${fmtMin(est.min)} ${est.mode === "walk" ? "on foot" : `by ${MODE[est.mode].label}`}` : ''}</div>` : ''}
    <div class="actions">
      <button class="btn accent" id="c-route"><svg><use href="#i-route"/></svg>Directions</button>
      ${me && dist < 120 ? `<button class="btn" id="c-start">${icon('i-nav')}Start now</button>` : ''}
      ${p.cat === 'move' && p.c === 'ist' ? '' : '<button class="btn" id="c-driver">Taxi card</button>'}
      ${p.tel ? `<a class="btn" href="tel:${esc(p.tel.replace(/[^+\d]/g, ''))}"><svg><use href="#i-phone"/></svg>Call</a>` : ''}
      <button class="btn" id="c-map">Show on map</button>
      <button class="btn" id="c-ask">${icon('i-sparkle')}Ask AI</button>
      ${appName(p) === 'Amap' ? `<a class="btn" href="${goUrl(p, est?.mode || 'walk')}" target="_blank" rel="noopener">Open in Amap</a>` : `<a class="btn" href="https://www.google.com/maps/search/?api=1&query=${encodeURIComponent(`${p.n} ${p.addr || ''} ${CITY[p.c].name}`)}" target="_blank" rel="noopener">Google reviews</a>`}
    </div>`;
  if (it && off(it)) html += '<div class="edit-row"><span class="grow">Not in the timing of this day</span><button class="btn small accent" id="e-skip">Add to the day</button></div>';
  else if (it) {
    html += `<details class="edit" ${ctx.edit ? 'open' : ''}><summary>Change this stop${icon('i-down')}</summary><div class="edit-grid">
      <label>Time<input type="time" id="e-t" value="${it.t || ''}"></label>
      <label>Minutes there<input type="number" inputmode="numeric" id="e-d" min="0" step="5" value="${it.d || 0}"></label>
      <button class="btn" id="e-up">${icon('i-up')}Earlier</button>
      <button class="btn" id="e-dn">${icon('i-down')}Later</button>
      <button class="btn wide" id="e-f" aria-pressed="${!!it.f}">${icon('i-lock')}${it.f ? 'Must be on time. Tap to make it flexible' : 'Flexible. Tap to fix the time'}</button>
      <button class="btn" id="e-skip">Leave out</button>
      <button class="btn ghost" id="e-del">Delete</button>
    </div></details>`;
  } else {
    html += `<div class="edit-row"><label>Add to <select id="a-day" class="btn small">${DATA.days.map((d) => `<option value="${d.date}" ${d.date === selDate ? 'selected' : ''}>${dateLabel(d.date)}</option>`).join('')}</select></label>
      <button class="btn small accent" id="a-add"><svg><use href="#i-plus"/></svg>Add</button></div>`;
  }
  openCard(html);
  $('#c-map').onclick = () => { closeCard(); flyToWgs(p.lat, p.lon, 17); };
  $('#c-ask').onclick = () => { closeCard(); showTab('ask'); window.TL_ASSIST?.askAbout(p); };
  $('#c-route').onclick = () => directionsTo(p); if ($('#c-start')) $('#c-start').onclick = () => directionsTo(p, true);
  $('#detail').dataset.poi = POI[id] ? id : ''; if (POI[id]) poiDetails(id);
  if ($('#c-driver')) $('#c-driver').onclick = () => openDriver(p);
  if (it && off(it)) $('#e-skip').onclick = () => { closeCard(); addBack(ctx.date, it.uid); redraw(); toast(`${p.n} is in the plan`); };
  else if (it) {
    const upd = () => { save(); renderDay(); drawDay(); refineDay(ctx.date); }; ctx.edit = true;
    $('#e-t').onchange = (e) => { it.t = e.target.value || undefined; delete it.by; upd(); };
    $('#e-d').onchange = (e) => { it.d = Math.max(0, +e.target.value || 0); upd(); };
    $('#e-f').onclick = () => { it.f = it.f ? 0 : 1; if (it.f && !it.t) { const r = schedule(ctx.date).rows.find((x) => x.it.uid === it.uid); it.t = fmtT(r?.start ?? 600); } upd(); openPlace(id, ctx); };
    const mv = (dir) => { const arr = S.days[ctx.date]; const i = arr.indexOf(it); let j = i + dir; while (arr[j] && off(arr[j])) j += dir; if (j < 0 || j >= arr.length) return; [arr[i], arr[j]] = [arr[j], arr[i]]; upd(); toast(`Now stop ${arr.filter((x) => !off(x)).indexOf(it) + 1}`); };
    $('#e-up').onclick = () => mv(-1); $('#e-dn').onclick = () => mv(1);
    $('#e-skip').onclick = () => { it.skip = true; upd(); closeCard(); toast(`${p.n} moved to If there's time`); };
    $('#e-del').onclick = () => { const was = S.days[ctx.date]; S.days[ctx.date] = was.filter((x) => x !== it); upd(); closeCard(); toast(`${p.n} deleted`, () => { S.days[ctx.date] = was; save(); redraw(); }); };
  } else {
    $('#a-add').onclick = () => {
      if (POI[id] && !S.places[id]) { const { kind, osm, det, ...keep } = POI[id]; S.places[id] = { ...keep, custom: 1 }; }
      const date = $('#a-day').value; const item = { p: id, d: p.cat === 'eat' ? 60 : p.cat === 'drink' ? 45 : 30, uid: newUid() };
      const at = bestInsertIndex(date, item); S.days[date].splice(at, 0, item); save();
      closeCard(); selectDay(date, false); toast(`Added to ${dateLabel(date)} as stop ${at + 1}`);
    };
  }
}
// one screen for the taxi: big local text for the driver on white, our own notes below
const SAY = { gz: '请送我们到', sz: '请送我们到', hk: '唔該，請送我們到', mo: '請送我們到', ist: 'Lütfen bizi buraya götürün', buc: 'Vă rog, duceți-ne la' };
// meter price: [currency, start, km in the start, per km]. Guangzhou 2024 tariff, Shenzhen 2.7, Hong Kong Jul 2024, Macau Feb 2024. No Istanbul: prices change too often
const METER = { gz: ['RMB', 12, 3, 2.6], sz: ['RMB', 10, 2, 2.7], hk: ['HKD', 29, 2, 10.5], mo: ['MOP', 21, 1.6, 9.1] };
function fare(p, leg) { const m = METER[p.c]; if (!m || !leg?.km) return ''; const k = leg.exact ? leg.km : leg.km * 1.3, f = m[1] + Math.max(0, k - m[2]) * m[3]; return `About ${m[0]} ${Math.round(f * 0.95 / 5) * 5}-${Math.round(f * 1.35 / 5) * 5} on the meter`; }
let awake = null;
async function stayAwake(on) { try { if (on) awake = await navigator.wakeLock?.request('screen'); else { await awake?.release(); awake = null; } } catch { /* the screen dims as usual */ } }
function big(html) { const el = $('#driver'); guard(); el.innerHTML = html; el.hidden = false; el.scrollTop = 0; stayAwake(true); const x = $('#d-close'); if (x) { x.onclick = hideBig; x.focus({ preventScroll: true }); } }
function hideBig() { $('#driver').hidden = true; stayAwake(false); }
function openDriver(p, row) {
  const leg = row?.leg || (me && km(me, p) < 120 ? estimateLeg(me, p, 'taxi', p.c) : null), [name, rest] = p.zh ? [p.zh.split('（')[0], (p.zh.match(/（(.+)）/) || [])[1]] : [p.n, p.addr], from = row?.from, near = from && Object.values(DATA.places).find((q) => q.pick && km(from, q) < 0.6);
  const cn = p.c === 'gz' || p.c === 'sz', facts = [leg?.min ? `${fmtMin(leg.min)}, ${fmtKm(leg.km)}` : '', p.fare || fare(p, leg)].filter(Boolean).join('. ');
  closeCard();
  big(`<div class="d-say zh">${SAY[p.c] || SAY.ist}</div><div class="big zh">${esc(name)}</div>${rest ? `<div class="d-ad zh">${esc(rest)}</div>` : ''}
    <div class="d-us">${p.zh ? `<b>${esc(p.n)}</b>` : ''}${p.zh && p.addr ? `<span>${esc(p.addr)}</span>` : ''}${near ? `<span>Pickup: ${esc(near.pick)}</span>` : ''}${facts ? `<span>${facts}</span>` : ''}${cn ? '<span>DiDi is inside Alipay: paste the address there</span>' : ''}</div>
    <div class="d-act"><button class="btn" id="d-copy">Copy address</button>${p.tel ? `<a class="btn" href="tel:${esc(p.tel.replace(/[^+\d]/g, ''))}">Call them</a>` : `<a class="btn" href="${goUrl(p, 'taxi')}" target="_blank" rel="noopener">${appName(p)}</a>`}<button class="btn" id="d-map">Follow on the map</button><button class="btn dark" id="d-close">Close</button></div>`);
  $('#d-copy').onclick = () => navigator.clipboard?.writeText(p.zh ? `${name}${rest ? ` ${rest}` : ''}` : `${p.n}, ${p.addr || CITY[p.c].name}`).then(() => { $('#d-copy').textContent = 'Copied'; }, () => {});
  $('#d-map').onclick = () => { hideBig(); if (me && km(me, p) < 120) NAV.open({ to: p, from: 'me', mode: 'taxi', date: row ? selDate : todayStr(), uid: row?.it?.uid }); else flyToWgs(p.lat, p.lon, 15); };
}
// any words to hold up to a shop assistant, waiter or pharmacist
function showWords(zh, en) { big(`<div class="big zh">${esc(zh)}</div><div class="d-us"><span>${esc(en)}</span></div><div class="d-act"><button class="btn dark" id="d-close">Close</button></div>`); }
function openQr(w) { big(`<div class="d-us"><b>${esc(w.title)}</b><span>${esc(niceDate(w.when))}</span></div><img class="d-qr" alt="QR code ${esc(w.code)}" src="${DATA.qr[w.qr]}"><div class="d-us"><span>Order ${esc(w.ref)}</span><span>Code ${esc(w.code)}</span></div><div class="d-act"><button class="btn dark" id="d-close">Close</button></div>`); }
const niceDate = (t) => String(t || '').replace(/(\d{4}-\d\d-\d\d) /, (m, d) => `${dateLabel(d)}, `);

/* ---------------- places pane ---------------- */
let pFilter = { q: '', c: null, cat: null };
function renderPlaces() {
  const el = $('#pane-places');
  if (!el.dataset.ready) {
    el.innerHTML = `<div class="search"><input id="p-q" type="search" placeholder="Filter your saved places" autocomplete="off">
      <div class="chips" id="p-chips"></div></div><div id="p-list"></div>`;
    $('#p-q').oninput = (e) => { pFilter.q = e.target.value.toLowerCase(); renderPlaceList(); };
    el.dataset.ready = 1;
  }
  const chips = [
    ...Object.entries(CITY).filter(([k]) => k !== 'buc' || TEST?.kind === 'here').map(([k, c]) => ({ k: 'c', v: k, label: c.name, color: c.hex })),
    ...Object.entries(CAT).map(([k, label]) => ({ k: 'cat', v: k, label })),
  ];
  $('#p-chips').innerHTML = chips.map((c) => `<button class="chip" data-k="${c.k}" data-v="${c.v}" aria-pressed="${pFilter[c.k] === c.v}">${c.color ? `<i style="--c:${c.color}"></i>` : ''}${c.label}</button>`).join('');
  for (const b of $$('#p-chips .chip')) b.onclick = () => { pFilter[b.dataset.k] = pFilter[b.dataset.k] === b.dataset.v ? null : b.dataset.v; renderPlaces(); };
  renderPlaceList();
}
function renderPlaceList() {
  let list = Object.entries(allPlaces()).map(([id, p]) => ({ id, p, dist: me ? km(me, p) : null }));
  if (pFilter.c) list = list.filter((x) => x.p.c === pFilter.c);
  if (pFilter.cat) list = list.filter((x) => x.p.cat === pFilter.cat);
  if (pFilter.q) list = list.filter((x) => `${x.p.n} ${x.p.zh || ''} ${x.p.note || ''} ${wordsOf(x.p)}`.toLowerCase().includes(pFilter.q));
  const order = Object.keys(CITY);
  list.sort((a, b) => (a.dist != null && b.dist != null ? a.dist - b.dist : order.indexOf(a.p.c) - order.indexOf(b.p.c)));
  $('#p-list').innerHTML = list.map(({ id, p, dist }) => `<button class="prow" data-id="${id}"><i style="--c:${CITY[p.c].hex}"></i><span><div class="n">${esc(p.n)}</div><div class="s">${CAT[p.cat] || ''}${p.note ? `, ${esc(p.note.slice(0, 60))}${p.note.length > 60 ? '...' : ''}` : ''}</div></span><span class="d">${dist != null ? fmtKm(dist) : ''}</span></button>`).join('') || '<p class="ask-empty">No places match</p>';
  for (const b of $$('#p-list .prow')) b.onclick = () => openPlace(b.dataset.id);
}

/* ---------------- wallet ---------------- */
function renderWallet() {
  const el = $('#pane-wallet'); const W = DATA.wallet;
  const td = todayStr(), on = DATA.days.some((d) => d.date === td), mins = nowMin();
  const passed = (w) => w.day && (td > w.day || (td === w.day && w.till && mins > tmin(w.till) + (tmin(w.till) < 360 ? 1440 : 0) + 30));
  const tickets = W.filter((w) => w.qr).sort((a, b) => !!passed(a) - !!passed(b)).map((w) => `<div class="ticket ${passed(w) ? 'gone' : ''}"><div class="t-main"><div class="t-title">${esc(w.title)}</div><div class="t-when">${esc(niceDate(w.when))}</div><div class="t-when">${esc(w.where || '')}</div>
    <div class="t-code">Order <b>${esc(w.ref)}</b><br>Code <b>${esc(w.code)}</b></div><div class="t-when">${esc(w.paid ? `Paid ${w.paid}` : '')}</div></div>
    <button class="t-qr" data-qr="${w.k}" aria-label="Show the QR code full screen: ${esc(w.title)}"><img alt="" src="${DATA.qr[w.qr]}"><span>Tap to enlarge</span></button></div>`).join('');
  const row = (w) => `<div class="wrow"><div class="a">${esc(w.title)}</div><div class="b">${esc(w.when || '')}</div><div class="c ${toBuy(w) ? 'alert' : ''}">${w.buy && !toBuy(w) ? 'Issued. The ticket is in the Trip.com app, the passport opens the gate' : `${esc(w.ref)}${w.note ? `. ${esc(w.note)}` : ''}`}</div>${w.tel ? `<a class="b" href="tel:${esc(w.tel.replace(/[^+\d]/g, ''))}">${esc(w.tel)}</a>` : ''}</div>`;
  const grp = (pre) => W.filter((w) => !w.qr && w.k.startsWith(pre)).map(row).join('');
  const today = on ? W.filter((w) => w.day && !passed(w) && (w.out ? w.day <= td && td <= w.out : w.day === td)) : [];
  const all = [...(DATA.todo || [])].sort((a, b) => !!S.todo?.[a.id] - !!S.todo?.[b.id] || a.by.localeCompare(b.by)), apps = all.filter((t) => t.g === 'app'), jobs = all.filter((t) => t.g !== 'app'), left = (l) => l.filter((t) => !S.todo?.[t.id]).length;
  const rows = (l) => l.map((t) => {
    const done = S.todo?.[t.id], late = !done && t.by < todayStr();
    return `<div class="todo ${done ? 'done' : ''}"><button class="chk" data-t="${t.id}" aria-pressed="${!!done}" aria-label="${done ? 'Mark not done' : 'Mark done'}: ${esc(t.x)}"><svg><use href="#i-check"/></svg></button><div><div class="a">${esc(t.x)}</div>${t.s ? `<div class="b">${esc(t.s)}</div>` : ''}${t.u ? `<a class="b get" href="https://play.google.com/store/apps/details?id=${esc(t.u)}" target="_blank" rel="noopener">Open in Google Play</a>` : `<div class="b ${late ? 'late' : ''}">${late ? 'Was due' : 'By'} ${dateLabel(t.by)}</div>`}</div></div>`;
  }).join('');
  const cutoff = ymd(new Date(clock().getTime() - 3 * 864e5)), old = on ? jobs.filter((t) => S.todo?.[t.id] || t.by < cutoff) : [], now = jobs.filter((t) => !old.includes(t));
  const lists = `<div class="section-h" id="w-todo">To do, ${left(now)} left</div>${rows(now)}${old.length ? `<details class="edit"><summary>Earlier, ${old.length}${icon('i-down')}</summary>${rows(old)}</details>` : ''}<div class="section-h">Apps to install, ${left(apps)} left</div>${rows(apps)}`;
  el.innerHTML = `${today.length ? `<div class="section-h">Today</div>${today.map((w) => (w.qr ? '' : row(w))).join('')}` : ''}${on ? tickets : `${lists}<div class="section-h">Tickets</div>${tickets}`}${on ? lists : ''}<div class="section-h">Train</div>${grp('t')}<div class="section-h">Flights</div>${grp('f')}<div class="section-h">Hotels</div>${grp('h')}<div class="section-h">Reservations</div>${grp('r')}<div class="section-h">Money and costs</div>${grp('m')}`;
  for (const b of $$('[data-qr]', el)) b.onclick = () => openQr(W.find((w) => w.k === b.dataset.qr));
  for (const b of $$('.todo .chk', el)) b.onclick = () => { S.todo = { ...S.todo, [b.dataset.t]: !S.todo?.[b.dataset.t] }; save(); renderWallet(); renderDay(); };
}

/* ---------------- guides: what to buy, take, show and know, all offline ---------------- */
let guide = null, gCity = null;
const gList = () => DATA.guides || [];
const anchor = (g, i, j) => `${g.id}-${i}-${j}`;
function guideHits(q) {
  const out = [];
  for (const g of gList()) if (g.title.toLowerCase().includes(q)) out.push({ id: g.id, title: 'Guide', n: g.title, at: '', r: -1 });
  for (const g of gList()) g.sec.forEach((s, i) => (s.items || []).forEach((x, j) => { if (`${x.n} ${x.zh || ''} ${x.s || ''}`.toLowerCase().includes(q)) out.push({ id: g.id, title: g.title, n: x.n, at: anchor(g, i, j), r: x.n.toLowerCase().includes(q) ? 0 : 1 }); }));
  return out.sort((a, b) => a.r - b.r).slice(0, 3);
}
function openGuide(id, at) { guide = id; gCity = null; showTab('guide'); snapTo('full'); if (at) { const e = document.getElementById(at); if (e) { e.scrollIntoView({ block: 'center' }); e.classList.add('hit'); } } }
function renderGuides() {
  const el = $('#pane-guide'), g = gList().find((x) => x.id === guide); $('#sheet-body').scrollTop = 0;
  if (!g) {
    el.innerHTML = `<div class="g-list">${gList().map((x) => `<button class="g-row" data-g="${x.id}"><span><b>${esc(x.title)}</b><small>${esc(x.sub)}</small></span>${icon('i-down')}</button>`).join('')}</div>`;
    for (const b of $$('[data-g]', el)) b.onclick = () => { guide = b.dataset.g; gCity = null; renderGuides(); snapTo('full'); };
    return;
  }
  const cities = [...new Set(g.sec.flatMap((s) => s.c || []))], day = dayObj(selDate)?.city; if (cities.length > 1 && !gCity) gCity = cities.includes(day) ? day : 'all';
  const show = (s) => !s.c || cities.length < 2 || gCity === 'all' || [].concat(s.c).includes(gCity), ticks = S.tick || {};
  el.innerHTML = `<div class="g-head"><button class="g-back" id="g-back" aria-label="All guides">${icon('i-down')}</button><h2>${esc(g.title)}</h2></div>
    ${cities.length > 1 ? `<div class="chips">${[['all', 'All'], ...cities.map((c) => [c, CITY[c].name])].map(([k, n]) => `<button class="chip" data-c="${k}" aria-pressed="${gCity === k}">${n}</button>`).join('')}</div>` : ''}
    ${g.lead ? `<p class="g-lead">${esc(g.lead)}</p>` : ''}
    ${g.sec.map((s, i) => (show(s) ? `<section><h3>${esc(s.h)}</h3>${s.p ? `<p>${esc(s.p)}</p>` : ''}${(s.items || []).map((x, j) => {
    const id = anchor(g, i, j);
    return `<div class="g-item ${ticks[id] ? 'done' : ''}" id="${id}">${s.tick ? `<button class="chk" data-tick="${id}" aria-pressed="${!!ticks[id]}" aria-label="${esc(s.tick)}: ${esc(x.n)}">${icon('i-check')}</button>` : ''}<div class="g-tx"><div class="a">${esc(x.n)}${x.v ? `<span class="v ${x.v[0]}">${esc(x.v[1])}</span>` : ''}</div>${x.pr ? `<div class="g-pr">${esc(x.pr)}</div>` : ''}${x.s ? `<div class="b">${esc(x.s)}</div>` : ''}${x.zh ? `<button class="g-zh zh" data-say="${esc(x.zh)}" data-en="${esc(x.n)}">${esc(x.zh)}<small>Show</small></button>` : ''}${x.tel ? `<a class="g-tel" href="tel:${esc(x.tel.replace(/[^+\d]/g, ''))}">${icon('i-phone')}${esc(x.tel)}</a>` : ''}${x.p && P(x.p) ? `<button class="g-tel" data-place="${esc(x.p)}">${icon('i-near')}On the map</button>` : ''}</div></div>`;
  }).join('')}</section>` : '')).join('')}`;
  $('#g-back').onclick = () => { guide = null; renderGuides(); };
  for (const b of $$('[data-c]', el)) b.onclick = () => { gCity = b.dataset.c; renderGuides(); };
  for (const b of $$('[data-say]', el)) b.onclick = () => showWords(b.dataset.say, b.dataset.en);
  for (const b of $$('[data-place]', el)) b.onclick = () => openPlace(b.dataset.place);
  for (const b of $$('[data-tick]', el)) b.onclick = () => { const k = b.dataset.tick, v = !S.tick?.[k]; S.tick = { ...S.tick, [k]: v }; save(); b.setAttribute('aria-pressed', v); b.closest('.g-item').classList.toggle('done', v); };
}

/* ---------------- settings ---------------- */
function openSettings() {
  const ai = LS.get('tm.ai', {});
  openCard(`<h3>Settings</h3>
    <div class="kv">
      <div><span>Theme</span><div class="chips">${['auto', 'light', 'dark'].map((t) => `<button class="chip" data-theme="${t}" aria-pressed="${S.prefs.theme === t}">${t[0].toUpperCase() + t.slice(1)}</button>`).join('')}</div></div>
      <div><span>Offline maps</span><button class="btn small" id="s-off">Save map tiles for all places</button><div class="progress" hidden id="s-prog"><span></span></div><div class="b" id="s-offtxt" style="font-size:13px;color:var(--text-2);margin-top:6px"></div></div>
      <div><span>Assistant</span>${ai.key ? 'API key saved on this phone' : 'No API key yet'} <button class="btn small ghost" id="s-ai">Change</button></div>
      <div><span>Your edits</span><button class="btn small" id="s-exp">Export plan</button> <button class="btn small ghost" id="s-reset">Reset all edits</button></div>
      <div><span>Test</span><button class="btn small" id="s-test">${TEST ? 'End the test' : 'Test the app before the trip'}</button></div>
      <div><span>App</span><button class="btn small" id="s-upd">Check for update</button> <button class="btn small ghost" id="s-lock">Lock</button></div>
    </div>`);
  for (const b of $$('[data-theme]', $('#detail'))) b.onclick = () => { S.prefs.theme = b.dataset.theme; save(); applyTheme(); openSettings(); };
  $('#s-off').onclick = saveOffline;
  $('#s-test').onclick = () => { if (TEST) { closeCard(); endTest(); } else openTest(); };
  $('#s-ai').onclick = () => { closeCard(); showTab('ask'); renderAsk(true); };
  $('#s-exp').onclick = () => { const a = document.createElement('a'); a.href = URL.createObjectURL(new Blob([JSON.stringify(S, null, 1)], { type: 'application/json' })); a.download = `trip-plan-${todayStr()}.json`; a.click(); };
  $('#s-reset').onclick = () => { if (confirm('Put every day back to the original plan? Your to-dos and saved places stay.')) { S = { ...freshState(), todo: S.todo, places: S.places, prefs: S.prefs }; save(); closeCard(); selectDay(selDate, true); } };
  $('#s-upd').onclick = async () => { const r = await navigator.serviceWorker?.getRegistration(); updAsked = true; try { await r?.update(); toast(r?.installing || r?.waiting ? 'New version found, loading it' : 'You have the newest version'); } catch { toast('Could not check. Try again with a connection'); } };
  $('#s-lock').onclick = () => { LS.del('tm.key'); location.reload(); };
}
function applyTheme() { if (S.prefs.theme === 'auto') document.documentElement.removeAttribute('data-theme'); else document.documentElement.dataset.theme = S.prefs.theme; }
function tileXY(lat, lon, z) { const n = 2 ** z; const x = Math.floor((lon + 180) / 360 * n); const r = lat * PI / 180; const y = Math.floor((1 - Math.log(Math.tan(r) + 1 / Math.cos(r)) / PI) / 2 * n); return [x, y]; }
async function saveOffline() {
  const urls = new Set();
  for (const p of Object.values(allPlaces())) {
    const cn = inMainland(p.lat, p.lon); if (!cn) continue; // OpenStreetMap tiles: no bulk download, they are cached as you look at them
    const [la, lo] = wgs2gcj(p.lat, p.lon);
    for (const [z, r] of [[11, 0], [13, 0], [14, 1], [15, 1], [16, 1], [17, 1]]) {
      const [x, y] = tileXY(la, lo, z);
      for (let dx = -r; dx <= r; dx++) for (let dy = -r; dy <= r; dy++) {
        const s = Math.abs(x + dx + y + dy) % 4;
        urls.add(`https://webrd0${s + 1}.is.autonavi.com/appmaptile?lang=en&size=1&scale=1&style=8&x=${x + dx}&y=${y + dy}&z=${z}`);
      }
    }
  }
  const list = [...urls]; let done = 0, fail = 0; const prog = $('#s-prog'); prog.hidden = false;
  const step = async () => { while (list.length) { const u = list.pop(); try { const r = await fetch(u, { mode: 'cors' }); if (!r.ok) fail++; } catch { fail++; } done++; if (done % 10 === 0 || !list.length) { $('#s-prog span').style.width = `${(done / urls.size) * 100}%`; $('#s-offtxt').textContent = `${done} of ${urls.size} tiles${fail ? `, ${fail} failed` : ''}`; } } };
  await Promise.all([step(), step(), step(), step()]);
  $('#s-offtxt').textContent = `Saved ${done - fail} of ${urls.size} mainland China tiles for offline use${fail ? `. ${fail} failed, try again on Wi-Fi` : ''}. Istanbul, Hong Kong and Macau map areas stay saved once you have looked at them.`;
  // routes for every day too
  for (const d of DATA.days) refineDay(d.date);
}

/* ---------------- directions: walk, taxi, public transport ---------------- */
const appName = (p) => (inMainland(p.lat, p.lon) || ['gz', 'sz'].includes(p.c) ? 'Amap' : 'Google Maps');
const TRANSIT = ['metro', 'tram', 'transit', 'ferry', 'bus'];
const PAY = {
  gz: 'Pay: scan the metro code in Alipay at the gate, or buy a token from the machine. Bags go through an X-ray, allow a few minutes.',
  sz: 'Pay: scan the metro code in Alipay at the gate, or buy a token from the machine. Bags go through an X-ray, allow a few minutes.',
  hk: 'Pay: Octopus, or tap a contactless bank card at MTR gates. On the tram you get on at the back and pay at the front when you leave.',
  buc: 'Pay: tap a contactless bank card at the gate.',
  ist: 'Pay: Istanbulkart at the gate. Every change of line is a new tap at a lower price.',
};
// Guangzhou and Shenzhen charge by distance: RMB 2 for 4 km, then +1 per 4, 6 and 8 km
function metroFare(o) {
  if (!['gz', 'sz'].includes(o.city)) return '';
  const d = o.railKm * 1.12; let f = 2; if (d > 4) f += Math.ceil((Math.min(d, 12) - 4) / 4); if (d > 12) f += Math.ceil((Math.min(d, 24) - 12) / 6); if (d > 24) f += Math.ceil((d - 24) / 8);
  return `about RMB ${f} each`;
}
function inkOn(hex) { const v = parseInt(hex.slice(1), 16); return ((v >> 16) * 299 + ((v >> 8) & 255) * 587 + (v & 255) * 114) / 1000 > 150 ? '#16191d' : '#fff'; }
const shortLine = (n) => n.replace(/^Line (\S+)( branch)?$/, '$1$2').replace(/ Line$/, '').replace(/^Tram \(.*/, 'Tram').replace(/^Ferry .*/, 'Ferry');
const pill = (r) => `<i class="ln" style="background:${r.color};color:${inkOn(r.color)}">${esc(shortLine(r.line))}</i>`;
const stName = (s) => `${esc(s.en)}${s.zh && s.zh !== s.en ? ` <span class="zh">${esc(s.zh)}</span>` : ''}`;

function transitSteps(o, depart, date) {
  let t = depart; const nye = o.city === 'hk' && date === '2026-12-31'; const li = [];
  o.legs.forEach((l, i) => {
    if (l.k === 'walk') {
      const prev = o.legs[i - 1], railOut = prev && ['metro', 'train'].includes(prev.mode);
      const txt = l.change ? `Change: walk to ${l.to ? `<b>${esc(l.to)}</b>` : 'the next platform'}`
        : l.to ? `Walk to <b>${esc(l.to)}</b>${l.zh ? ` <span class="zh">${esc(l.zh)}</span>` : ''}${l.exitIn && ['metro', 'train'].includes(o.legs[i + 1]?.mode) ? `, entrance ${esc(l.exitIn)}` : ''}`
          : `${l.exitOut && railOut ? `Leave by <b>exit ${esc(l.exitOut)}</b>, then walk` : 'Walk'} to your destination`;
      li.push(`<li class="w"><span class="tk"><svg><use href="#i-walk"/></svg></span><div>${txt}<small>${l.min} min, ${fmtKm(l.km)}</small></div></li>`);
      if (t != null) t += l.min; return;
    }
    const board = t != null ? t + l.wait : null; let warn = '';
    if (board != null && l.last && !nye) {
      const late = (v) => { const m = tmin(v); return m < 240 ? m + 1440 : m; }, b = board < 240 ? board + 1440 : board;
      if (b > late(l.last) - 5) warn = `<div class="late">Last train is ${l.last}. Too late for this one, take a taxi.</div>`; else if (b < tmin(l.first || '00:00')) warn = `<div class="late">First train is ${l.first}.</div>`;
    }
    const dir = l.loop ? `direction of ${stName(l.next)}` : l.toward?.en ? `towards ${stName(l.toward)}` : '';
    const mid = l.stops.slice(1, -1);
    const when = l.dep ? `Leaves ${l.dep}${o.also?.length && l === o.rides[0] ? `, then ${o.also.join(', ')}` : ''}` : nye && l.mode === 'metro' ? 'Trains run all night on 31 Dec' : l.last ? `First ${l.first || '-'}, last ${l.last}` : '';
    li.push(`<li class="r" style="--lc:${l.color}"><span class="tk">${shortLine(l.line).length > 4 ? `<i class="ln" style="background:${l.color};color:${inkOn(l.color)}"><svg><use href="#${(MODE[l.mode] || MODE.metro).icon}"/></svg></i>` : pill(l)}</span><div>${i && o.legs[i - 1].k === 'ride' ? 'Change here to' : 'Take'} <b>${esc(l.line)}</b> ${dir}<small>From ${stName(l.from)}${when ? `. ${when}` : ''}</small>
      ${mid.length ? `<details><summary>${l.n} stops, ${l.min} min</summary>${mid.map((s) => `<span>${stName(s)}</span>`).join('')}</details>` : `<small>${l.mode === 'ferry' ? 'Crossing' : '1 stop'}, ${l.min} min</small>`}
      <div class="off">Get off at <b>${stName(l.to)}</b></div>${warn}</div></li>`);
    if (t != null) t += l.wait + 1 + l.min;
  });
  return `<ol class="tr-steps">${li.join('')}</ol>`;
}
function transitHtml(o, i, depart, date, open) {
  const bits = [o.changes ? `${o.changes} change${o.changes > 1 ? 's' : ''}` : 'No changes', `${o.walk} min on foot`, metroFare(o)].filter(Boolean).join(', ');
  const clock = o.live ? `${o.rides[0].dep}` : depart != null ? `${fmtT(depart)} - ${fmtT(depart + o.min)}` : '';
  return `<details class="tr-opt" ${open ? 'open' : ''} data-i="${i}"><summary><b>${fmtMin(o.min)}</b><span class="pills">${o.rides.map(pill).join('')}</span><span class="clk">${clock}</span><small>${bits}</small></summary>${transitSteps(o, depart, date)}</details>`;
}
function transitLines(o, layer, faded) {
  const all = [];
  for (const l of o.legs) {
    const pts = (l.k === 'ride' ? l.stops : [l.a, l.b]).filter(Boolean).map((s) => disp(s.lat, s.lon)); if (pts.length < 2) continue; all.push(...pts);
    if (l.k === 'walk') { layer.addLayer(L.polyline(pts, { color: '#565e68', weight: 4, opacity: faded ? 0.3 : 0.9, dashArray: '1 8', lineCap: 'round', interactive: false })); continue; }
    layer.addLayer(L.polyline(pts, { color: '#fff', weight: 9, opacity: faded ? 0.3 : 0.9, interactive: false }));
    layer.addLayer(L.polyline(pts, { color: l.color, weight: 5, opacity: faded ? 0.35 : 1, interactive: false }));
    for (const s of [l.from, l.to]) { const m = L.circleMarker(disp(s.lat, s.lon), { radius: 5, color: l.color, weight: 3, fillColor: '#fff', fillOpacity: 1, opacity: faded ? 0.4 : 1 }); m.bindTooltip(esc(s.en)); layer.addLayer(m); }
  }
  return all;
}

function openLeg(date, uid, start) {
  const { rows } = schedule(date, { fromNow: S.prefs.fromNow || start }); const r = rows.find((x) => x.it.uid === uid);
  if (!r?.leg || !r.from) return;
  const depart = r.leg.min != null && r.arrive != null ? r.arrive - r.leg.min : null, here = me && km(me, r.p) < 120;
  NAV.open({ from: r.fromMe || (start && here) ? 'me' : r.from, to: r.p, mode: r.leg.mode === 'transit' ? 'metro' : r.leg.mode, via: r.it.via, depart: start && here ? null : depart, date, uid, start: start && here });
}
const directionsTo = (p, start) => NAV.open({ to: p, date: todayStr(), start: start && me && km(me, p) < 120 });
// where to start when the user is far away: the stop or hotel of the trip closest to the place
function tripStart(p) {
  const near = [...(S.days[selDate] || []).map((it) => P(it.p)), ...Object.values(DATA.places).filter((q) => q.cat === 'stay')].filter((q) => q && q !== p && km(q, p) < 60);
  return near.sort((x, y) => (y.cat === 'stay') - (x.cat === 'stay') || km(x, p) - km(y, p))[0] || null;
}
const LIVE = { hk: ['+08:00', 'Asia/Hong_Kong'], buc: ['+02:00', 'Europe/Bucharest'] };      // cities with bus timetables
function live(a, b, city, date, min, busOnly) {
  const when = new Date(`${date}T00:00:00${LIVE[city][0]}`); when.setMinutes(when.getMinutes() + Math.max(0, Math.round(min)));
  return liveOptions(a, b, when, busOnly, LIVE[city][1], city);
}

/* ---------------- search: any place, shop, brand or address ---------------- */
let sTimer, sSeq = 0;
const KIND = { convenience: 'Convenience store', fast_food: 'Fast food', train_station: 'Station', bus_stop: 'Bus stop', attraction: 'Sight', place_of_worship: 'Temple or church', mall: 'Shopping mall', department_store: 'Department store', chemist: 'Chemist', atm: 'ATM', yes: 'Place', house: 'Address', residential: 'Street', tertiary: 'Street', secondary: 'Street', primary: 'Street', pedestrian: 'Street' };
const kindOf = (v) => KIND[v] || (v ? v[0].toUpperCase() + v.slice(1).replace(/_/g, ' ') : 'Place');
// a map result outside the trip cities must not be labelled as one of them
const placeCity = (p) => (p.c === 'buc' && km(p, { lat: 44.4353, lon: 26.1025 }) > 25 ? 'Romania' : CITY[p.c].name);
const FOODISH = /cafe|restaurant|fast_food|food|bakery|ice_cream/, DRINKISH = /bar|pub|biergarten|brewery/, MOVEISH = /station|stop|terminal|aerodrome|halt|platform/;
const NEAR_WORDS = { supermarket: /^(super ?market|grocer|market|convenience|shop)/i, cafe: /^(cafe|coffee)/i, food: /^(food|restaurant|eat|dinner|lunch)/i, bar: /^(bar|pub|beer|drinks)/i, pharmacy: /^(pharm|chemist|drugstore)/i, atm: /^(atm|cash|bank)/i, toilets: /^(toilet|wc|restroom|bathroom)/i, metro: /^(metro|subway|mtr|station)/i };
let looked = false, sArea = null, picker = null;      // looked: the user moved the map or chose a day, so searching there makes sense
function searchCentre() {
  const c = centerWgs(), mid = { lat: c[0], lon: c[1] }, far = me && km(me, mid) >= 25, mine = me && (sArea ? sArea === 'me' : !looked || !far);
  return { ...(mine ? { lat: me.lat, lon: me.lon, mine: 1 } : mid), far, mid };
}
function pickPlace(title, cb) { picker = { title, cb }; openSearch(); }

function openSearch(keep) {
  if (keep !== true) sArea = null; guard();
  const el = $('#search'); const c = searchCentre(), city = placeCity({ c: cityAt(c.lat, c.lon), lat: c.lat, lon: c.lon }), v0 = keep === true ? $('#q')?.value || '' : '';
  el.innerHTML = `<div class="s-top"><button class="s-back" id="q-back" aria-label="Close search"><svg><use href="#i-down"/></svg></button>
      <input id="q" type="search" enterkeyhint="search" placeholder="${picker ? picker.title : 'Place, shop, brand or address'}" autocomplete="off" autocapitalize="off" spellcheck="false" aria-label="Search the map"></div>
    ${picker && me ? '<button class="prow s-me" id="q-me"><i style="--c:#2a7be4"></i><span><div class="n">Your location</div></span><span class="d"></span></button>' : ''}<div class="chips s-cats" ${picker ? 'hidden' : ''}>${NEAR.map(([k, label, , , col]) => `<button class="chip" data-k="${k}"><i style="--c:${col}"></i>${label}</button>`).join('')}</div>
    ${c.far ? `<div class="chips s-area"><button class="chip" data-area="me" aria-pressed="${!!c.mine}">Around me</button><button class="chip" data-area="map" aria-pressed="${!c.mine}">${CITY[cityAt(c.mid.lat, c.mid.lon)].name}</button></div>` : `<div class="s-where">Searching ${c.mine ? 'around you' : 'around the middle of the map'}, ${city}</div>`}<div id="q-list"></div>`;
  el.hidden = false; $('#q').focus();
  $('#q-back').onclick = closeSearch;
  $('#q').oninput = (e) => { clearTimeout(sTimer); const v = e.target.value.trim(); localRows(v, c); if (v.length > 1) sTimer = setTimeout(() => runSearch(v, c), 450); else sSeq++; };
  $('#q').onkeydown = (e) => { if (e.key === 'Enter') { e.preventDefault(); clearTimeout(sTimer); e.target.blur(); const v = e.target.value.trim(); if (v) runSearch(v, c); } if (e.key === 'Escape') closeSearch(); };
  for (const b of $$('.s-cats .chip', el)) b.onclick = () => searchNearby(b.dataset.k, c.lat, c.lon);
  for (const b of $$('.s-area .chip', el)) b.onclick = () => { sArea = b.dataset.area; openSearch(true); };
  if ($('#q-me')) $('#q-me').onclick = () => { const cb = picker.cb; closeSearch(); cb('me'); };
  $('#q').value = v0; localRows(v0, c); if (v0.length > 1) runSearch(v0, c);
}
function closeSearch() { clearTimeout(sTimer); sSeq++; picker = null; $('#search').hidden = true; }
const rowHtml = (id, p, sub, col) => `<div class="prow-w"><button class="prow" data-id="${esc(id)}"><i style="--c:${col}"></i><span><div class="n">${esc(p.n)}${p.zh && p.zh !== p.n ? ` <span class="zh">${esc(p.zh.split('（')[0])}</span>` : ''}</div><div class="s">${esc(sub)}</div></span><span class="d">${me && km(me, p) < 120 ? fmtKm(km(me, p)) : ''}</span></button>${picker ? '' : `<button class="row-dir" data-dir="${esc(id)}" aria-label="Directions to ${esc(p.n)}"><svg><use href="#i-nav"/></svg></button>`}</div>`;
function bindRows(root) {
  for (const b of $$('.prow[data-id]', root)) b.onclick = () => pickResult(b.dataset.id);
  for (const b of $$('.row-dir', root)) b.onclick = () => { const p = P(b.dataset.dir); remember(b.dataset.dir); closeSearch(); closeCard(); directionsTo(p); };
}
function remember(id) { const p = P(id); if (!POI[id]) return; const rec = LS.get('tm.recent', []).filter((r) => r.id !== id); rec.unshift({ id, p }); LS.set('tm.recent', rec.slice(0, 8)); }
const WORDS = { eat: 'food restaurant eat', drink: 'bar drinks cocktail', see: 'sight', relax: 'spa massage hamam sauna bath', beer: 'craft beer taproom', spooky: 'spooky dark strange', michelin: 'michelin star', bib: 'michelin bib gourmand', view: 'view rooftop' };
const wordsOf = (p) => [p.cat, ...(p.tags || [])].map((k) => WORDS[k] || '').join(' ');
function localRows(v, c) {
  const q = v.toLowerCase(); let html = '';
  if (!q) {
    const rec = LS.get('tm.recent', []); for (const r of rec) POI[r.id] = POI[r.id] || r.p;
    html = rec.length ? `<div class="section-h">Recent</div>${rec.map((r) => rowHtml(r.id, r.p, r.p.kind || '', 'var(--text-3)')).join('')}` : '<p class="muted">Try "7-Eleven", "Starbucks", "Migros", "Canton Tower" or a street name.</p>';
  } else {
    const here = cityAt(c.lat, c.lon), rank = (p) => (`${p.n} ${p.zh || ''}`.toLowerCase().includes(q) ? 0 : wordsOf(p).includes(q) ? 1 : (p.note || '').toLowerCase().includes(q) ? 2 : 9);
    const mine = Object.entries(allPlaces()).map(([id, p]) => [id, p, rank(p)]).filter((x) => x[2] < 9)
      .sort((a, b) => a[2] + (a[1].c === here ? 0 : 1.5) - b[2] - (b[1].c === here ? 0 : 1.5) || km(c, a[1]) - km(c, b[1])).slice(0, 6);
    const tips = q.length > 2 ? guideHits(q) : [];
    const cat = Object.entries(NEAR_WORDS).find(([, re]) => re.test(q))?.[0], N = cat && NEAR.find((x) => x[0] === cat);
    if (N) html += `<button class="prow" id="q-cat"><i style="--c:${N[4]}"></i><span><div class="n">${N[1]} near ${c.mine ? 'you' : 'here'}</div><div class="s">Show all on the map, closest first</div></span><span class="d"></span></button>`;
    const tipsHtml = tips.length ? `<div class="section-h">In the guides</div>${tips.map((g) => `<button class="prow" data-guide="${g.id}" data-at="${g.at}"><i style="--c:var(--text-3)"></i><span><div class="n">${esc(g.n)}</div><div class="s">${esc(g.title)}</div></span><span class="d"></span></button>`).join('')}` : '';
    const mineHtml = mine.length ? `<div class="section-h">In your trip</div>${mine.map(([id, p]) => rowHtml(id, p, `${placeCity(p)}, ${CAT[p.cat] || ''}`, CITY[p.c].hex)).join('')}` : '';
    html += mine[0]?.[2] === 0 ? mineHtml + tipsHtml : tipsHtml + mineHtml;      // a place with that name first, then the tips
    html += '<div id="q-map"><p class="muted">Searching the map</p></div>';
  }
  $('#q-list').innerHTML = html; bindRows($('#q-list')); for (const b of $$('[data-guide]', $('#q-list'))) b.onclick = () => { closeSearch(); openGuide(b.dataset.guide, b.dataset.at); }; const N = $('#q-cat'); if (N) N.onclick = () => searchNearby(Object.entries(NEAR_WORDS).find(([, re]) => re.test(q))[0], c.lat, c.lon);
}
// second map search for when Photon is down. Blocked in mainland China, so only outside it. Same shape as a Photon answer.
let phDown = 0;
async function backupSearch(q, c) {
  if (inMainland(c.lat, c.lon)) return null;
  const j = await fetchJson(`https://nominatim.openstreetmap.org/search?${new URLSearchParams({ q, format: 'jsonv2', limit: '10', namedetails: '1', 'accept-language': 'en', viewbox: [c.lon - 0.4, c.lat + 0.3, c.lon + 0.4, c.lat - 0.3].map((n) => n.toFixed(3)).join(','), bounded: '1' })}`, 9000);
  return j && { features: j.map((e) => ({ properties: { name: e.name, names: Object.values(e.namedetails || {}), osm_type: e.osm_type[0].toUpperCase(), osm_id: e.osm_id, osm_value: e.type, street: (e.display_name || '').split(', ').slice(1, 3).join(', ') }, geometry: { coordinates: [+e.lon, +e.lat] } })) };
}
async function runSearch(v, c) {
  const seq = ++sSeq, cn = inMainland(c.lat, c.lon);
  if (!$('#q-map')) localRows(v, c);
  // two looks at once: what is within walking distance, and the best match anywhere
  const ph = (x) => fetchJson(`https://photon.komoot.io/api/?${new URLSearchParams({ q: v, lat: c.lat.toFixed(4), lon: c.lon.toFixed(4), lang: 'en', ...x })}`, 9000);
  const dy = 0.013, dx = dy / Math.cos(c.lat * PI / 180);
  const both = () => (Date.now() < phDown ? [null, null] : Promise.all([ph({ limit: '15', bbox: [c.lon - dx, c.lat - dy, c.lon + dx, c.lat + dy].map((n) => n.toFixed(4)).join(',') }), ph({ limit: '15' })]));
  let [close, wide] = await both();
  if (!close && !wide && navigator.onLine !== false) { await wait(1500); if (seq !== sSeq) return; [close, wide] = await both(); if (!close && !wide) { phDown = Date.now() + 120e3; if (seq !== sSeq) return; wide = await backupSearch(v, c); } }
  const j = close || wide ? { features: [...(wide?.features || []), ...(close?.features || [])] } : null;
  if (seq !== sSeq || !$('#q-map')) return;
  const hits = []; const seen = [];
  for (const f of j?.features || []) {
    const t = f.properties, [lon, lat] = f.geometry.coordinates; const name = t.name || [t.housenumber, t.street].filter(Boolean).join(' '); if (!name) continue;
    if (seen.some((s) => s.name === name && km(s, { lat, lon }) < 0.08)) continue; seen.push({ name, lat, lon });
    const id = `poi_${(t.osm_type || 'N').toLowerCase()}${t.osm_id}`, val = t.osm_value || '';
    POI[id] = POI[id] || { n: name, c: cityAt(lat, lon), cat: FOODISH.test(val) ? 'eat' : DRINKISH.test(val) ? 'drink' : MOVEISH.test(val) ? 'move' : 'see', lat, lon, addr: [[t.housenumber, t.street].filter(Boolean).join(' '), t.district, t.city || t.state].filter((x, i, a) => x && x !== name && a.indexOf(x) === i).join(', '), kind: kindOf(val), osm: `${(t.osm_type || 'N')[0]}${t.osm_id}` };
    hits.push([id, POI[id]]);
  }
  // branches of one chain: closest first; otherwise the best match leads and nothing far away crowds the list
  const word = v.toLowerCase().replace(/[^\p{L}\p{N}]/gu, ''), same = (p) => p.n.toLowerCase().replace(/[^\p{L}\p{N}]/gu, '').includes(word);
  const exact = (p) => p.n.toLowerCase().replace(/[^\p{L}\p{N}]/gu, '').startsWith(word), chain = hits.filter(([, p]) => exact(p)).length > 3;
  if (chain) hits.sort((a, b) => same(b[1]) - same(a[1]) || km(c, a[1]) - km(c, b[1])); else hits.sort((a, b) => exact(b[1]) - exact(a[1]));
  const generic = !/\S\s+\S/.test(v) && Object.values(NEAR_WORDS).some((re) => re.test(v.trim()));
  if (hits.filter(([, p]) => km(c, p) < 60).length > (generic ? 0 : 4)) for (let i = hits.length - 1; i >= 0; i--) if (km(c, hits[i][1]) >= 60) hits.splice(i, 1);
  // half-matching names on another continent help nobody
  for (let i = hits.length - 1; i >= 0; i--) { const p = hits[i][1]; if (!same(p) && km(c, p) > 300 && !Object.values(DATA.places).some((x) => km(x, p) < 40)) hits.splice(i, 1); }
  hits.splice(20);
  const amap = cn ? `<a class="prow" href="https://uri.amap.com/search?keyword=${encodeURIComponent(v)}&city=${encodeURIComponent(CITY[cityAt(c.lat, c.lon)].amap)}&src=tripline&callnative=1" target="_blank" rel="noopener"><i style="--c:var(--accent)"></i><span><div class="n">Search "${esc(v)}" in Amap</div><div class="s">Fuller shop list for mainland China</div></span><span class="d"></span></a>` : '';
  const near = hits.filter(([, p]) => km(c, p) < 60);
  $('#q-map').innerHTML = (hits.length ? `<div class="section-h">On the map${near.length > 1 ? '<button class="btn small" id="q-all">Show all</button>' : ''}</div>${hits.map(([id, p]) => rowHtml(id, p, [p.kind, p.addr].filter(Boolean).join(', '), 'var(--text-3)')).join('')}` : `<p class="muted">${j ? `Nothing on the map for "${esc(v)}".` : 'Map search needs a connection. Your own places still work.'}</p>`) + amap;
  bindRows($('#q-map')); if ($('#q-all')) $('#q-all').onclick = () => { dropDots(near.map((x) => x[0]), '#c2410c'); closeSearch(); };
}
function pickResult(id) {
  const p = P(id); if (!p) return;
  if (picker) { const { cb } = picker; closeSearch(); cb(p); return; }
  if (POI[id]) { remember(id); dropDots([id], '#c2410c', false); }
  closeSearch(); if (visible > snaps().half) snapTo('half'); flyToWgs(p.lat, p.lon, 17, 0.27); openPlace(id);
}
function dropDots(ids, col, fit = true) {
  layers.near.clearLayers(); if (!ids.length) return;
  const pts = ids.map((id) => P(id)); if (fit) { if (visible > snaps().half) snapTo('half'); fitWgs(pts.slice(0, 25)); }
  for (const id of ids) {
    const p = P(id), m = L.circleMarker(disp(p.lat, p.lon), { radius: 8, color: '#fff', weight: 2, fillColor: col, fillOpacity: 1 });
    m.bindTooltip(esc(p.n), { direction: 'top', offset: [0, -6] }); m.on('click', () => openPlace(id)); layers.near.addLayer(m);
  }
}
// opening hours, phone and website of a searched place
async function poiDetails(id) {
  const p = POI[id]; if (!p?.osm || p.det) return; p.det = 1;
  if (inMainland(p.lat, p.lon)) { // Nominatim is blocked there: at least get the Chinese name, for the driver card
    const f = (await photonAt(p.lat, p.lon, { lang: 'default', radius: '0.1', limit: '30' }))?.features.find((x) => `${x.properties.osm_type}${x.properties.osm_id}` === p.osm), n = f?.properties.name;
    if (n && /[\u4e00-\u9fff]/.test(n)) { p.zh = n; if ($('#detail').dataset.poi === id && !$('#detail').hidden) openPlace(id); }
    return;
  }
  const j = await fetchJson(`https://nominatim.openstreetmap.org/lookup?osm_ids=${p.osm}&format=jsonv2&extratags=1&namedetails=1&accept-language=en`, 8000); const e = j?.[0]; if (!e) return;
  const t = e.extratags || {}, nd = e.namedetails || {};
  p.note = [t.cuisine && kindOf(t.cuisine.split(';')[0]), t.opening_hours && `Hours: ${t.opening_hours}`].filter(Boolean).join('. ') || p.note; p.tel = t.phone || t['contact:phone'] || p.tel; if (p.c !== 'ist') p.zh = nd['name:zh'] || (/[\u4e00-\u9fff]/.test(nd.name || '') ? nd.name : undefined) || p.zh;
  if ((p.note || p.tel || p.zh) && $('#detail').dataset.poi === id && !$('#detail').hidden) openPlace(id);
}

/* ---------------- nearby categories ---------------- */
const NEAR = [
  ['supermarket', 'Supermarket', ['supermarket', 'convenience store'], '超市', '#1f7a4d'],
  ['cafe', 'Cafe', ['cafe'], '咖啡', '#8a5a2b'],
  ['food', 'Food', ['restaurant', 'fast food'], '美食', '#c2410c'],
  ['bar', 'Bar', ['bar', 'pub'], '酒吧', '#7c3aed'],
  ['pharmacy', 'Pharmacy', ['pharmacy'], '药店', '#0e7490'],
  ['atm', 'ATM', ['atm'], 'ATM', '#334155'],
  ['toilets', 'Toilets', ['toilets'], '厕所', '#475569'],
  ['metro', 'Metro', ['station', 'subway entrance'], '地铁站', '#1d4ed8'],
];
function cityAt(lat, lon) {
  if (lon < 27.5 || (lon < 40 && lat > 42.1)) return 'buc';
  if (lon < 60) return 'ist';
  if (inPoly(lon, lat, HK_POLY)) return 'hk';
  if (lon > MO_BOX[0] && lon < MO_BOX[2] && lat > MO_BOX[1] && lat < MO_BOX[3]) return 'mo';
  return lon > 113.72 ? 'sz' : 'gz';
}
function amapMore(label, url) {
  document.querySelector('.amap-more')?.remove();
  const a = document.createElement('a'); a.href = url; a.target = '_blank'; a.rel = 'noopener'; a.className = 'btn small accent amap-more'; a.textContent = 'More in Amap';
  document.body.appendChild(a); setTimeout(() => a.remove(), 15000);
}
const wait = (ms) => new Promise((r) => setTimeout(r, ms));
async function fetchJson(url, ms = 12000) {
  const ctl = new AbortController(); const tm = setTimeout(() => ctl.abort(), ms);
  try { const r = await fetch(url, { signal: ctl.signal }); return r.ok ? await r.json() : null; } catch { return null; } finally { clearTimeout(tm); }
}
// OpenStreetMap data through Nominatim (1 request a second, as its policy asks)
async function nearbyPlaces(phrases, lat, lon, radius) {
  const dLat = radius / 111000, dLon = radius / (111000 * Math.cos(lat * PI / 180));
  const box = [lon - dLon, lat + dLat, lon + dLon, lat - dLat].map((v) => v.toFixed(5)).join(',');
  const out = new Map(); let ok = false;
  for (const [i, ph] of phrases.entries()) {
    if (i) await wait(1100);
    const j = await fetchJson(`https://nominatim.openstreetmap.org/search?q=${encodeURIComponent(ph)}&format=jsonv2&limit=40&bounded=1&viewbox=${box}&extratags=1&namedetails=1&accept-language=en`);
    if (!j) continue; ok = true;
    for (const e of j) out.set(`${e.osm_type}${e.osm_id}`, e);
  }
  return ok ? [...out.values()] : null;
}
// same search through Photon, which answers from mainland China where Nominatim is blocked
const PHOTON_TAGS = { supermarket: ['shop:supermarket', 'shop:convenience'], cafe: ['amenity:cafe'], food: ['amenity:restaurant', 'amenity:fast_food'], bar: ['amenity:bar', 'amenity:pub'], pharmacy: ['amenity:pharmacy', 'shop:chemist'], atm: ['amenity:atm', 'amenity:bank'], toilets: ['amenity:toilets'], metro: ['railway:station', 'railway:subway_entrance'] };
const photonAt = (lat, lon, x) => fetchJson(`https://photon.komoot.io/reverse?${new URLSearchParams({ lat: lat.toFixed(5), lon: lon.toFixed(5), lang: 'en', ...x })}`, 10000);
async function nearbyPhoton(k, lat, lon, radius) {
  const res = await Promise.all(PHOTON_TAGS[k].map((t) => photonAt(lat, lon, { radius: (radius / 1000).toFixed(1), limit: '40', osm_tag: t })));
  if (res.every((r) => !r)) return null;
  return res.flatMap((r) => r?.features || []).map((f) => { const t = f.properties, [x, y] = f.geometry.coordinates; return { osm_type: { N: 'node', W: 'way', R: 'relation' }[t.osm_type] || 'node', osm_id: t.osm_id, lat: y, lon: x, name: t.name, ph: 1, display_name: ['', ...[[t.housenumber, t.street].filter(Boolean).join(' ') || t.locality, t.district].filter(Boolean)].join(', ') }; });
}
async function searchNearby(k, lat, lon) {
  const [, label, phrases, zh, col] = NEAR.find((x) => x[0] === k);
  const cn = inMainland(lat, lon), city = cityAt(lat, lon);
  const [glat, glon] = wgs2gcj(lat, lon);
  const amapUrl = `https://uri.amap.com/search?keyword=${encodeURIComponent(zh)}&center=${glon},${glat}&radius=1500&src=tripline&callnative=1`;
  const radius = 1200;
  closeCard(); closeSearch(); toast(`Looking for ${label.toLowerCase()} nearby`);
  const els = (!cn && await nearbyPlaces(phrases, lat, lon, radius)) || await nearbyPhoton(k, lat, lon, radius);
  layers.near.clearLayers(); $('#toast').classList.remove('show');
  if (!els) { toast(cn ? 'Map search is unreachable. Use Amap' : 'Nearby search needs a connection'); if (cn) amapMore(label, amapUrl); return; }
  const here = { lat, lon };
  const list = els.map((e) => ({ e, la: +e.lat, lo: +e.lon })).filter((x) => km(here, { lat: x.la, lon: x.lo }) * 1000 <= radius * 1.45)
    .sort((x, y) => km(here, { lat: x.la, lon: x.lo }) - km(here, { lat: y.la, lon: y.lo })).slice(0, 60);
  const ids = [];
  for (const { e, la, lo } of list) {
    const t = e.extratags || {}, nd = e.namedetails || {};
    const name = nd['name:en'] || e.name || nd.name || label;
    const id = `poi_${e.osm_type[0]}${e.osm_id}`;
    const note = [t.cuisine && t.cuisine.replace(/[;_]/g, ', '), t.brand && t.brand !== name && t.brand, t.opening_hours && `Hours: ${t.opening_hours}`].filter(Boolean).join('. ');
    POI[id] = { n: name, zh: nd['name:zh'] || (cn || city === 'hk' || city === 'mo' ? nd.name : undefined), c: city, cat: ['cafe', 'food'].includes(k) ? 'eat' : k === 'bar' ? 'drink' : k === 'metro' ? 'move' : 'see', lat: la, lon: lo, note, addr: e.display_name?.split(',').slice(1, 3).join(',').trim(), tel: t.phone || t['contact:phone'], kind: label, osm: e.ph ? `${e.osm_type[0].toUpperCase()}${e.osm_id}` : undefined };
    ids.push(id);
  }
  const n = list.length;
  if (!n) { toast(`No ${label.toLowerCase()} mapped within ${fmtKm(radius / 1000)}${cn ? '. Try Amap' : ''}`); if (cn) amapMore(label, amapUrl); return; }
  dropDots(ids, col);
  openCard(`<h3>${label}</h3><div class="sub">${n} within ${fmtKm(radius / 1000)}, closest first</div><div class="near-list">${ids.slice(0, 25).map((id) => rowHtml(id, POI[id], [POI[id].addr, POI[id].note].filter(Boolean).join('. '), col)).join('')}</div>`);
  bindRows($('#detail'));
  if (cn) amapMore(label, amapUrl);
}

/* ---------------- places named by another AI ---------------- */
const plain = (s) => (s || '').normalize('NFD').replace(/[\u0300-\u036f]/g, '').replace(/ı/g, 'i').toLowerCase().replace(/[^\p{L}\p{N}]/gu, '');
const alike = (a, b, min = 0.4) => { const x = plain(a), y = plain(b), n = Math.min(x.length, y.length); return n >= (/[\u4e00-\u9fff]/.test(x + y) ? 2 : 4) && (x === y || (n / Math.max(x.length, y.length) >= min && (x.includes(y) || y.includes(x)))); };
// en, zh: the names it gave. Saved places win; then the map, only when the name really matches. Never a guessed pin.
async function findPlace(en, zh, c) {
  // saved places need a nearly full match: "Tin Hau Temple, Causeway Bay" is not the one in Yau Ma Tei
  const core = (s) => (s || '').replace(/\b(restaurant|hotel|cafe|the|guangzhou|shenzhen|hong kong|macau|istanbul)\b/gi, ' ').trim() || s;
  const ownAt = (min) => Object.entries(allPlaces()).filter(([, p]) => km(c, p) < 60 && (alike(core(en), core(p.n), min) || (zh && p.zh && alike(zh, p.zh.split('（')[0], min)))).sort((a, b) => km(c, a[1]) - km(c, b[1]))[0]?.[0];
  const own = ownAt(0.8); if (own) return own;
  // one lookup at a time: the free map search refuses bursts
  let hit = null, answered = false;
  for (const q of new Set([zh, en].filter(Boolean))) {
    const ask = () => fetchJson(`https://photon.komoot.io/api/?${new URLSearchParams({ q, lat: c.lat.toFixed(4), lon: c.lon.toFixed(4), limit: '10', lang: /[\u4e00-\u9fff]/.test(q) ? 'default' : 'en' })}`, 9000);
    let g = Date.now() < phDown ? null : await ask();
    if (!g && navigator.onLine !== false) { phDown = Math.max(phDown, Date.now() + 120e3); g = await backupSearch(q, c); await wait(800); }
    if (!g) continue; answered = true;
    hit = g.features.map((f) => ({ t: f.properties, lat: f.geometry.coordinates[1], lon: f.geometry.coordinates[0] })).filter((h) => h.t.name && km(c, h) < 60 && [h.t.name, ...(h.t.names || [])].some((n) => alike(q, n)) && !/bus_stop|parking/.test(h.t.osm_value)).sort((a, b) => km(c, a) - km(c, b))[0];
    if (hit) break; await wait(300);
  }
  if (!hit) return ownAt(0.6) || (answered ? '' : null);
  const t = hit.t, id = `poi_${(t.osm_type || 'N').toLowerCase()}${t.osm_id}`, val = t.osm_value || '';
  POI[id] = POI[id] || { n: en || t.name, zh: zh || undefined, c: cityAt(hit.lat, hit.lon), cat: FOODISH.test(val) ? 'eat' : DRINKISH.test(val) ? 'drink' : MOVEISH.test(val) ? 'move' : 'see', lat: hit.lat, lon: hit.lon, addr: [[t.housenumber, t.street].filter(Boolean).join(' '), t.district, t.city || t.state].filter((x, i, a) => x && a.indexOf(x) === i).join(', '), kind: kindOf(val), osm: `${(t.osm_type || 'N')[0]}${t.osm_id}` };
  return id;
}

/* ---------------- assistant ---------------- */
import('./assistant.js').then((m) => { window.TL_ASSIST = m; }).catch(() => {});
function renderAsk(forceSetup) { if (window.TL_ASSIST) window.TL_ASSIST.render($('#pane-ask'), API, forceSetup); else $('#pane-ask').innerHTML = '<p class="ask-empty">Loading</p>'; }
const API = {
  get nav() { return NAV; },   get data() { return DATA; }, get state() { return S; }, get me() { return me; }, get selDate() { return selDate; },
  transit: (a, b, m) => TR?.options(a, b, m) || [],
  P, allPlaces, schedule, optimizeDay, makeFit, bestInsertIndex, estimateLeg, fetchRoute, km, fmtT, tmin, todayStr, nowMin, now: clock, get test() { return TEST; }, dateLabel, CITY, CAT,
  save, newUid, freshState,
  refresh(date) { if (date) { selDate = date; over = false; } renderDays(); renderDay(); drawPins(); drawDay(); if (date) refineDay(date); },
  get over() { return over; }, showTrip, track,
  focusPlace(id) { const p = P(id); if (p) flyToWgs(p.lat, p.lon, 16); },
  focusDay(date) { selectDay(date, true); },
  setState(s) { S = s; save(); },
  // undo one reply: only the days it changed go back, everything else stays
  putBack(old, days, places) { for (const d of days) if (old.days[d]) S.days[d] = old.days[d]; for (const k of places || []) if (!Object.values(S.days).some((a) => a.some((x) => x.p === k))) delete S.places[k]; save(); },
  goUrl, findPlace, cityAt, toast,
  get here() { if (me) return { lat: me.lat, lon: me.lon, gps: 1 }; const c = centerWgs(); return { lat: c[0], lon: c[1] }; },
  mainland: (p) => inMainland(p.lat, p.lon),
  row: (id, sub) => rowHtml(id, P(id), sub, '#c2410c'),
  results(ids, html) { if (ids.length) dropDots(ids, '#c2410c'); openCard(html); bindRows($('#detail')); },
  // Claude is not offered in mainland China, Hong Kong or Macau: where the phone really is, by GPS, else by its time zone
  get noAsk() {
    const z = Intl.DateTimeFormat().resolvedOptions().timeZone, c = me && TEST?.kind !== 'trip' ? (inMainland(me.lat, me.lon) ? 'cn' : cityAt(me.lat, me.lon)) : { 'Asia/Shanghai': 'cn', 'Asia/Urumqi': 'cn', 'Asia/Hong_Kong': 'hk', 'Asia/Macau': 'mo' }[z];
    return { cn: 'mainland China', hk: 'Hong Kong', mo: 'Macau' }[c] || '';
  },
};

/* ---------------- test modes ---------------- */
// 'here': a practice day around the user, real GPS and real clock. 'trip': the dot and the clock are moved to a trip day.
// Both work on a copy of the plan (tm.test), so the real plan (tm.state) is never touched.
let TRIP = null, moving = false;
function testData() {
  TRIP = TRIP || { days: DATA.days, places: DATA.places };
  const on = TEST?.kind === 'here';
  DATA.days = on ? [TEST.day, ...TRIP.days] : TRIP.days;
  DATA.places = on ? { ...TRIP.places, ...DATA.practice.places, b_start: TEST.start } : TRIP.places;
}
function openTest() {
  let date = selDate; const home = todayStr() < DATA.days[0].date && DATA.practice;
  openCard(`<h3>Test the app</h3><div class="sub">Tests use a copy. Your real plan stays as it is.</div>
    ${home ? `<div class="test-opt"><h4>Practice day in Bucharest</h4><p>Six short stops with your real location, the real metro and a pretend booking. Go out and follow it.</p><button class="btn accent" id="t-here">Start from where I am</button></div>` : ''}
    <div class="test-opt"><h4>Pretend to be on the trip</h4><p>The clock and your blue dot move to the day you pick. Next stop takes you through it.</p>
      <div class="chips" id="t-days">${DATA.days.map((d) => `<button class="chip" data-d="${d.date}" aria-pressed="${d.date === date}"><i style="--c:${CITY[d.city].hex}"></i>${dateLabel(d.date)}</button>`).join('')}</div><button class="btn accent" id="t-trip">Start this day</button></div>`);
  if (home) $('#t-here').onclick = startHere;
  for (const b of $$('#t-days .chip')) b.onclick = () => { date = b.dataset.d; for (const x of $$('#t-days .chip')) x.setAttribute('aria-pressed', x === b); };
  $('#t-trip').onclick = () => startTrip(date);
}
const copyState = () => { const s = JSON.parse(JSON.stringify(S)); s.prefs.fromNow = true; return s; };
function startHere() {
  const q = DATA.practice, m0 = nowMin(), pos = gps || { lat: 44.4353, lon: 26.1025 };
  if (!gps) toast('No location yet. Starting at University Square');
  const start = { n: gps ? 'Your starting point' : 'University Square', c: 'buc', cat: 'stay', lat: pos.lat, lon: pos.lon, note: 'Where the practice day began.' };
  const items = [{ p: 'b_start', t: fmtT(m0), d: 0, x: 'Start' }, ...q.items.map(({ in: after, ...it }) => {
    if (after == null) return it;
    const t = Math.ceil((m0 + after) / 15) * 15; if (t < 1380) return { ...it, t: fmtT(t) }; const { f, ...rest } = it; return rest;   // too late in the evening for a booking
  })];
  const date = todayStr(), st = copyState(); st.days[date] = items.map((it, i) => ({ ...it, uid: `${date}-${i}` }));
  TEST = { kind: 'here', date, off: 0, real: Date.now(), day: { date, tz: 2, city: 'buc', title: q.title, items }, start, state: st };
  beginTest();
}
function startTrip(date) {
  const st = copyState(); for (const it of st.days[date]) { delete it.done; delete it.at; }
  const a = st.days[date].find((it) => !it.skip), p = P(a.p), at = new Date(`${date}T${a.t || '09:00'}:00`);
  TEST = { kind: 'trip', date, off: at.getTime() - Date.now(), real: Date.now(), pos: { lat: p.lat, lon: p.lon }, state: st };
  beginTest();
}
function beginTest() {
  testData(); S = TEST.state; me = TEST.kind === 'trip' ? { ...TEST.pos, acc: 15, t: Date.now() } : gps;
  save(); closeCard(); follow = false; $('#btn-locate').classList.remove('on'); layers.temp.clearLayers(); drawMe(); drawTestBar(); selectDay(TEST.date, true); snapTo('half');
}
function endTest() {
  if (!TEST) return; const { theme } = S.prefs, todo = S.todo;
  TEST = null; LS.del('tm.test'); testData(); S = loadState(); S.prefs.theme = theme; S.todo = todo; save();
  me = gps; follow = false; layers.temp.clearLayers(); drawMe(); drawTestBar();
  const t = todayStr(); if (dayObj(t)) selectDay(t, true); else { selDate = DATA.days[0].date; showTrip(); } toast('Test ended. Your real plan is unchanged');
}
function drawTestBar() {
  const el = $('#testbar'); el.hidden = !TEST; document.body.classList.toggle('testing', !!TEST); if (!TEST) { el.innerHTML = ''; if (map) layout(); return; }
  if (!el.firstChild) {
    el.innerHTML = `<span class="tb-t"></span>${TEST.kind === 'trip' ? '<button class="btn small accent" id="tb-next">Next stop</button><button class="btn small" id="tb-late">+30 min</button>' : ''}<button class="btn small" id="tb-end">End</button>`;
    $('#tb-end').onclick = () => { if (!moving) endTest(); };
    if ($('#tb-next')) { $('#tb-next').onclick = nextStop; $('#tb-late').onclick = () => { if (moving) return; TEST.off += 30 * 60e3; afterMove(); }; }
  }
  layout();
  $('.tb-t', el).innerHTML = TEST.kind === 'trip' ? `<b>${fmtT(nowMin())}</b> ${dateLabel(todayStr())}` : '<b>Practice day</b>';
}
function setClock(m) { TEST.off += (m - nowMin()) * 60e3; }
function afterMove() { track(true); save(); drawTestBar(); renderDays(); renderDay(); drawDay(); drawMe(); refineDay(selDate); $('#pane-day .now-row')?.scrollIntoView({ block: 'center' }); }
// the way between two points as drawn on the map: metro stops, the road, or a straight line
function legPath(r, from) {
  if (r.leg?.plan) return r.leg.plan.legs.flatMap((l) => (l.k === 'ride' ? l.stops : [l.a, l.b]).filter(Boolean).map((s) => [s.lat, s.lon]));
  const prof = r.leg?.mode === 'walk' ? 'foot' : r.leg?.mode === 'taxi' ? 'car' : null;
  return (prof && routeCache.get(legKey(prof, from, r.p))?.g) || [[from.lat, from.lon], [r.p.lat, r.p.lon]];
}
async function nextStop() {
  if (moving || !TEST) return; NAV.close();
  if (selDate !== TEST.date) selectDay(TEST.date, false);
  if (TEST.at) { const it = S.days[TEST.date].find((x) => x.uid === TEST.at); if (it) it.done = true; if (TEST.leave > nowMin()) setClock(TEST.leave); TEST.at = null; }   // finish the stop we are at
  const r = schedule(TEST.date, { fromNow: true }).rows.find((x) => x.isNow);
  if (!r) { afterMove(); toast('End of the day. End the test, or pick another day'); return; }
  const from = { ...me }, path = legPath(r, from), t0 = nowMin(), t1 = Math.max(t0, r.start), end = r.end, uid = r.it.uid;
  moving = true; $('#tb-next').disabled = true;
  try {
    if (km(from, r.p) > 0.03) {
      fitWgs([from, r.p]); if (visible > snaps().half) snapTo('half');
      const len = [0]; for (let i = 1; i < path.length; i++) len.push(len[i - 1] + km({ lat: path[i - 1][0], lon: path[i - 1][1] }, { lat: path[i][0], lon: path[i][1] }));
      const total = len[len.length - 1] || 1, ms = matchMedia('(prefers-reduced-motion: reduce)').matches ? 0 : 2600; await new Promise((ok) => setTimeout(ok, ms ? 450 : 0));
      const s0 = performance.now(), base = TEST.off;
      await new Promise((ok) => { const step = () => {
        const f = ms ? Math.min(1, (performance.now() - s0) / ms) : 1, want = f * total; let i = 1; while (i < len.length - 1 && len[i] < want) i++;
        const g = Math.min(1, Math.max(0, (want - len[i - 1]) / ((len[i] - len[i - 1]) || 1)));
        me = { lat: path[i - 1][0] + (path[i][0] - path[i - 1][0]) * g, lon: path[i - 1][1] + (path[i][1] - path[i - 1][1]) * g, acc: 15, t: Date.now() };
        TEST.off = base + (t1 - t0) * 60e3 * f; drawMe(); drawTestBar(); if (f < 1) setTimeout(step, 33); else ok();
      }; step(); });
    }
    me = { lat: r.p.lat, lon: r.p.lon, acc: 15, t: Date.now() }; TEST.pos = { lat: r.p.lat, lon: r.p.lon }; if (t1 > nowMin()) setClock(t1); TEST.at = uid; TEST.leave = end;
  } finally { moving = false; if ($('#tb-next')) $('#tb-next').disabled = false; }
  afterMove(); toast(`${fmtT(t1)}, at ${r.p.n}`);
}
// after a reload, carry on with a running test unless it is stale
function resumeTest() {
  const t = LS.get('tm.test', null); if (!t) return;
  TEST = t; if (!t.state || Date.now() - t.real > 6 * 3600e3 || (t.kind === 'here' && t.date !== todayStr())) { TEST = null; LS.del('tm.test'); return; }
  testData(); S = TEST.state; me = t.kind === 'trip' ? { ...t.pos, acc: 15, t: Date.now() } : gps;
}

/* ---------------- boot ---------------- */
async function boot() {
  if ('serviceWorker' in navigator) {
    const had = !!navigator.serviceWorker.controller, t0 = performance.now();
    navigator.serviceWorker.addEventListener('controllerchange', () => {
      if (!had) return;
      const busy = NAV?.nav || NAV?.route || picker || !$('#detail').hidden || /INPUT|TEXTAREA/.test(document.activeElement?.tagName || '');
      if (updAsked || (!busy && performance.now() - t0 < 20000)) location.reload(); else toast('Updated. The new version shows next time you open the app');
    });
    navigator.serviceWorker.register('sw.js').catch(() => {});
  }
  DATA = await unlock(); TR = createTransit(DATA.metro);
  S = loadState(); save(); applyTheme();
  gps = LS.get('tm.me', null); if (gps && Date.now() - gps.t > 6 * 3600e3) gps = null;
  me = gps; resumeTest();
  initMap(); initSheet();
  NAV = createNav({
    $, $$, esc, fmtMin, fmtT, fmtKm, km, disp, MODE, LS, map, layers, goUrl, appName, estimateLeg, openDriver, closeCard, guard, pickPlace, tripStart, live, transitHtml, transitLines, pill, stName, nowMin, cityFor: (a, b) => TR.cityFor(a, b),
    get me() { return me; }, transit: (a, b, m) => TR.options(a, b, m), liveCity: (c) => !!LIVE[c], pay: (c) => `${PAY[c] ? `${PAY[c]} ` : ''}Times are estimates`,
    showMapFor(lat, lon, to) { const want = inMainland(to.lat, to.lon) ? 'cn' : 'int'; if (want !== mode) setMode(want, [lat, lon], 14); },
    setFollow(v) { follow = v; $('#btn-locate').classList.toggle('on', v); }, sim: () => TEST?.kind === 'trip',
    setMe(lat, lon, min) { me = { lat, lon, acc: 8, t: Date.now() }; TEST.off += min * 60e3; TEST.pos = { lat, lon }; drawMe(); },
    saveMode(date, uid, m) { const it = (S.days[date] || []).find((x) => x.uid === uid); if (it) { it.via = m; save(); renderDay(); drawDay(); } },
    arrived(date, uid) { const it = (S.days[date] || []).find((x) => x.uid === uid); if (!it) return; if (TEST?.kind === 'trip') { TEST.at = uid; TEST.leave = nowMin() + (it.d || 0); } else if (!it.d) it.done = true; save(); renderDay(); drawDay(); },
    showDay(on) { for (const k of ['route', 'stops', 'pins']) { if (on) layers[k].addTo(map); else map.removeLayer(layers[k]); } },
    afterNav() { this.showDay(true); drawTestBar(); renderDay(); drawDay(); drawMe(); },
  });
  const t = todayStr();
  const first = DATA.days[0].date, last = DATA.days[DATA.days.length - 1].date;
  const start = TEST ? TEST.date : DATA.days.find((d) => d.date === t) ? t : t < first ? first : last;
  drawTestBar(); track(true); selectDay(start, true); if (!TEST && !dayObj(t)) showTrip();      // before and after the trip: the whole picture first
  dayNow = todayStr(); startGeo(); navigator.storage?.persist?.().catch(() => {});
  for (const b of $$('.tabs button')) b.onclick = () => showTab(b.dataset.tab);
  $('#overlay').onclick = closeCard;
  $('#btn-settings').onclick = openSettings;
  $('#btn-search').onclick = openSearch;
  $('#btn-fit').onclick = () => { layers.temp.clearLayers(); whole = !whole; fitDay(whole); };
  $('#btn-locate').onclick = () => {
    if (!me) { toast(geoErr || 'Waiting for your location'); return; }
    follow = !follow; $('#btn-locate').classList.toggle('on', follow);
    if (follow) flyToWgs(me.lat, me.lon, 16);
  };
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') { if (!$('#driver').hidden) hideBig(); else { if ($('#detail').hidden && NAV.route) NAV.close(); closeCard(); } } });
  const tick = () => { if (moving || (NAV.nav && !NAV.nav.done)) return; newDay(); drawTestBar(); track(true); if (!over && selDate === todayStr() && S.prefs.fromNow) { renderDay(); drawDay(); } };
  setInterval(tick, 60000); document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'visible') { tick(); if (awake) stayAwake(true); } });
}
boot();
window.TL = API;
