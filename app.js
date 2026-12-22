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
  mo: { name: 'Macau', color: 'var(--c-mo)', hex: '#a77712', amap: '澳门', far: 'taxi' },
};
const CAT = { stay: 'Stay', move: 'Transport', eat: 'Eat', drink: 'Drink', see: 'See', relax: 'Relax' };
const MODE = {
  walk: { label: 'walk', icon: 'i-walk' }, taxi: { label: 'taxi', icon: 'i-car' }, metro: { label: 'metro', icon: 'i-metro' },
  tram: { label: 'tram', icon: 'i-metro' }, bus: { label: 'bus', icon: 'i-metro' }, transit: { label: 'transit', icon: 'i-metro' },
  train: { label: 'train', icon: 'i-train' }, ferry: { label: 'ferry', icon: 'i-ferry' }, flight: { label: 'flight', icon: 'i-plane' },
};

let DATA = null;            // decrypted base data
let S = null;               // user state (edits)
let selDate = null;         // selected day
let selUid = null;          // highlighted stop
let me = null;              // {lat, lon, acc, t}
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
const HK_POLY = [[113.82, 22.15], [114.45, 22.15], [114.45, 22.56], [114.22, 22.56], [114.1, 22.535], [114.03, 22.51], [113.95, 22.495], [113.9, 22.47], [113.82, 22.36]];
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
const fmtMin = (m) => (m < 60 ? `${Math.round(m)} min` : `${Math.floor(m / 60)} h ${String(Math.round(m % 60)).padStart(2, '0')}`);

/* ---------------- time ---------------- */
const tmin = (t) => { if (!t) return null; const [h, m] = t.split(':').map(Number); return h * 60 + m; };
const fmtT = (m) => { m = Math.round(m); const d = ((m % 1440) + 1440) % 1440; return `${String(Math.floor(d / 60)).padStart(2, '0')}:${String(d % 60).padStart(2, '0')}`; };
const todayStr = () => { const d = new Date(); return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`; };
const nowMin = () => { const d = new Date(); return d.getHours() * 60 + d.getMinutes(); };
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
  return { v: 1, days, places: {}, prefs: { fromNow: true, theme: 'auto' } };
}
function loadState() {
  const s = LS.get('tm.state', null);
  if (!s || s.v !== 1) return freshState();
  const f = freshState();
  for (const d of Object.keys(f.days)) if (!s.days[d]) s.days[d] = f.days[d];
  s.prefs = { ...f.prefs, ...(s.prefs || {}) };
  s.places = s.places || {};
  return s;
}
function save() { LS.set('tm.state', S); }
const POI = {};
const P = (id) => S.places[id] || DATA.places[id] || POI[id];
const allPlaces = () => ({ ...DATA.places, ...S.places });

/* ---------------- legs + schedule ---------------- */
function legKey(m, a, b) { return `${m}:${a.lat.toFixed(5)},${a.lon.toFixed(5)};${b.lat.toFixed(5)},${b.lon.toFixed(5)}`; }
function estimateLeg(a, b, via, city) {
  const k = km(a, b);
  if (['train', 'ferry', 'flight'].includes(via)) return { mode: via, km: k, min: null, scheduled: true };
  if (k < 0.03) return { mode: 'walk', km: 0, min: 0 };
  let m = via;
  if (!m) m = k <= 1.4 ? 'walk' : (CITY[city]?.far || 'taxi');
  if (m === 'car') m = 'taxi';
  let min;
  if (m === 'walk') min = k * 1.3 / 4.6 * 60;
  else if (m === 'taxi') { const r = k * 1.35; min = r / Math.min(75, 24 + r * 0.9) * 60 + 8; } // city streets slow, expressways fast
  else if (m === 'bus') { const r = k * 1.3; min = r / Math.min(60, 22 + r * 0.8) * 60 + 12; }
  else min = k * 1.2 / (28 + Math.min(k, 20) * 0.6) * 60 + 12; // metro, tram, transit; long lines run faster
  const cached = routeCache.get(legKey(m === 'walk' ? 'foot' : 'car', a, b));
  if (cached && (m === 'walk' || m === 'taxi')) min = m === 'walk' ? cached.min : cached.min * 1.25 + 6;
  return { mode: m, km: cached && (m === 'walk' || m === 'taxi') ? cached.km : k, min: Math.max(1, Math.round(min)) };
}
function cityOf(p) { return p.c; }

function schedule(date, { fromNow } = {}) {
  const items = S.days[date] || [];
  const isToday = date === todayStr();
  const useNow = fromNow && isToday;
  const rows = [];
  let prevP = null, prevEnd = null, lastStart = -1, nowInserted = false;
  // a booking whose start time has passed means everything up to it is behind us, even if nothing was ticked
  const now = nowMin(); let behind = -1, busyUntil = 0;
  if (useNow) items.forEach((it, i) => { const t = tmin(it.t); if (it.f && !it.skip && t != null && t <= now) { behind = i; busyUntil = t + (it.d || 0); } });
  const firstLive = useNow ? items.findIndex((it, i) => i > behind && !it.done && !it.skip && !(i === 0 && !it.d && items.length > 1)) : -1;
  items.forEach((it, idx) => {
    const p = P(it.p);
    const row = { it, p, idx, leg: null, late: 0, wait: 0 };
    if (it.skip) { row.skipped = true; rows.push(row); return; }
    if (useNow && firstLive > 0 && idx < firstLive && me) { row.past = true; row.start = row.end = tmin(it.t) ?? 0; prevP = p; rows.push(row); return; }
    let target = tmin(it.t);
    if (target != null && lastStart >= 0 && target < lastStart - 360) target += 1440;
    let arrive;
    if (useNow && idx === firstLive && me) {
      row.fromMe = true; row.from = me;
      const leg = estimateLeg(me, p, it.via, p.c);
      row.leg = leg; arrive = Math.max(now, busyUntil) + (leg.min ?? 0);
      if (lastStart >= 0 && arrive < lastStart - 360) arrive += 1440;
      nowInserted = true;
    } else if (prevP == null) {
      arrive = target ?? (useNow && idx === firstLive ? nowMin() : 9 * 60);
    } else {
      const leg = estimateLeg(prevP, p, it.via, p.c);
      row.leg = leg; row.from = prevP;
      arrive = leg.scheduled && target != null ? target : prevEnd + (leg.min ?? 0);
    }
    let start = arrive;
    if (target != null && (it.f || prevP == null)) { start = Math.max(arrive, target); row.wait = Math.max(0, target - arrive); row.late = it.f ? Math.max(0, arrive - target) : 0; }
    const open = tmin(p.open);
    if (open != null && start < open && start > open - 240) { row.wait += open - start; start = open; }
    row.arrive = arrive; row.start = start; row.end = start + (it.d || 0);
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
  const startIdx = fromNow && isToday ? Math.max(0, items.findIndex((it) => !it.done && !it.skip)) : 0;
  const head = items.slice(0, startIdx), rest = items.slice(startIdx);
  // anchors: fixed items, the first item, the last item, and anything with a scheduled (train/ferry/flight) arrival
  const isAnchor = (it, i, arr) => it.f || i === 0 && head.length === 0 || i === arr.length - 1 || ['train', 'ferry', 'flight'].includes(it.via) || it.skip || it.done;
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
  const after = dayCost(next, date);
  if (after < before - 0.5) { S.days[date] = next; save(); return { changed: true, saved: Math.round(before - after) }; }
  return { changed: false, saved: 0 };
}
function makeFit(date) {
  const changed = [];
  for (let guard = 0; guard < 25; guard++) {
    const { rows } = schedule(date, { fromNow: S.prefs.fromNow });
    const late = rows.find((r) => !r.skipped && !r.past && r.it.f && r.late > 5);
    if (!late) break;
    const cands = rows.filter((r) => !r.skipped && !r.past && !r.it.f && !r.it.done && r.idx < late.idx && r.it.d > 0 && r.p.cat !== 'stay' && r.p.cat !== 'move');
    if (!cands.length) break;
    let best = null, bestScore = Infinity;
    for (const c of cands) {
      c.it.skip = true;
      const after = schedule(date, { fromNow: S.prefs.fromNow }).rows.find((x) => x.it.uid === late.it.uid);
      c.it.skip = false;
      const score = after.late - (c.it.o ? 45 : 0) + c.it.d * 0.05;
      if (score < bestScore) { bestScore = score; best = c; }
    }
    best.it.skip = true; changed.push(best.it);
  }
  // second pass: bring back skipped stops (closest to the booking first) while every booking still fits
  const fits = () => !schedule(date, { fromNow: S.prefs.fromNow }).rows.some((r) => !r.skipped && !r.past && r.it.f && r.late > 5);
  for (const it of [...changed].reverse()) { it.skip = false; if (!fits()) it.skip = true; }
  const skipped = changed.filter((it) => it.skip).map((it) => P(it.p).n);
  if (changed.length) save();
  return skipped;
}
function bestInsertIndex(date, newItem) {
  const items = S.days[date]; let best = items.length, bestCost = Infinity;
  for (let i = 1; i <= items.length; i++) { const cand = [...items.slice(0, i), newItem, ...items.slice(i)]; const c = dayCost(cand, date); if (c < bestCost) { bestCost = c; best = i; } }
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
  while (routeBusy < 1 && routeQueue.length) {
    const job = routeQueue.shift(); routeBusy++;
    const base = job.profile === 'foot' ? 'https://routing.openstreetmap.de/routed-foot/route/v1/foot/' : 'https://routing.openstreetmap.de/routed-car/route/v1/driving/';
    fetch(`${base}${job.a.lon},${job.a.lat};${job.b.lon},${job.b.lat}?overview=full&geometries=geojson`)
      .then((r) => { if (r.status === 429) { job.tries = (job.tries || 0) + 1; if (job.tries < 3) { setTimeout(() => { routeQueue.unshift(job); pumpRoutes(); }, 4000 * job.tries); return { retry: 1 }; } return {}; } return r.json(); })
      .then((j) => {
        if (j?.retry) return 'retry';
        const rt = j.routes?.[0]; if (!rt) return null;
        let coords = rt.geometry.coordinates; if (coords.length > 240) { const step = Math.ceil(coords.length / 240); coords = coords.filter((_, i) => i % step === 0 || i === coords.length - 1); }
        const v = { min: rt.duration / 60, km: rt.distance / 1000, g: coords.map(([x, y]) => [+y.toFixed(5), +x.toFixed(5)]) };
        routeCache.set(job.key, v); persistRoutes(); return v;
      })
      .catch(() => null)
      .then((v) => { if (v === 'retry') { routeBusy--; return; } setTimeout(() => { routeBusy--; job.resolve(v); pumpRoutes(); }, 1100); });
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
  Promise.all(jobs).then(() => { clearTimeout(refineTimer); refineTimer = setTimeout(() => { if (selDate === date) { renderDay(); drawDay(); } }, 150); });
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
  map.on('zoomend', drawPins);
  map.on('dragstart', () => { if (follow) { follow = false; $('#btn-locate').classList.remove('on'); } });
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
function flyToWgs(lat, lon, z) {
  const want = inMainland(lat, lon) ? 'cn' : 'int';
  if (want !== mode) setMode(want, [lat, lon], z);
  map.flyTo(disp(lat, lon), z ?? Math.max(map.getZoom(), 16), { duration: 0.6 });
}
function fitWgs(points, pad = true) {
  if (!points.length) return;
  const midLat = points.reduce((s, p) => s + p.lat, 0) / points.length, midLon = points.reduce((s, p) => s + p.lon, 0) / points.length;
  const want = inMainland(midLat, midLon) ? 'cn' : 'int';
  if (want !== mode) setMode(want, [midLat, midLon], 13);
  const b = L.latLngBounds(points.map((p) => disp(p.lat, p.lon)));
  const peek = currentVisible();
  map.fitBounds(b, { paddingTopLeft: [24, 96], paddingBottomRight: [64, (pad ? Math.min(peek, innerHeight * 0.55) : 0) + 24], maxZoom: 16, animate: true });
}
function markerIcon(n, color, cls = '') { return L.divIcon({ className: '', html: `<div class="mk ${cls}" style="--mc:${color}">${n}</div>`, iconSize: [26, 26], iconAnchor: [13, 13] }); }

function drawPins() {
  layers.pins.clearLayers();
  if (!map || map.getZoom() < 12.5) return;
  const inDay = new Set((S.days[selDate] || []).map((it) => it.p));
  for (const [id, p] of Object.entries(allPlaces())) {
    if (inDay.has(id)) continue;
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
  layers.route.clearLayers(); layers.stops.clearLayers();
  if (!selDate) return;
  const d = dayObj(selDate);
  const { rows } = schedule(selDate, { fromNow: S.prefs.fromNow });
  const seen = new Map(); let n = 0, prev = null;
  for (const r of rows) {
    if (r.skipped) continue; n++;
    const color = CITY[r.p.c].hex;
    const from = r.fromMe ? me : prev;
    if (from && r.leg && r.leg.mode !== 'flight' && r.leg.km > 0.03) {
      const prof = r.leg.mode === 'walk' ? 'foot' : r.leg.mode === 'taxi' ? 'car' : null;
      const cached = prof && routeCache.get(legKey(prof, from, r.p));
      const pts = cached ? cached.g.map(([la, lo]) => disp(la, lo)) : [disp(from.lat, from.lon), disp(r.p.lat, r.p.lon)];
      const done = r.it.done || r.past;
      const style = r.leg.mode === 'walk' ? { weight: 5, opacity: done ? 0.35 : 0.95 }
        : r.leg.mode === 'taxi' ? { weight: 4, opacity: done ? 0.3 : 0.85, dashArray: cached ? null : '2 8' }
        : { weight: 3, opacity: done ? 0.3 : 0.75, dashArray: '1 9' };
      layers.route.addLayer(L.polyline(pts, { color: '#fff', weight: style.weight + 4, opacity: style.opacity * 0.9, lineCap: 'round', interactive: false }));
      layers.route.addLayer(L.polyline(pts, { color, lineCap: 'round', lineJoin: 'round', interactive: false, ...style }));
    }
    const key = r.it.p;
    const label = seen.has(key) ? `${seen.get(key)}` : `${n}`;
    if (!seen.has(key)) seen.set(key, n);
    const cls = [r.it.f ? 'fixed' : '', r.it.done ? 'done' : '', r.it.uid === selUid ? 'sel' : '', r.p.approx ? 'approx' : ''].join(' ');
    const m = L.marker(disp(r.p.lat, r.p.lon), { icon: markerIcon(label, color, cls), zIndexOffset: r.it.uid === selUid ? 1000 : n, title: r.p.n });
    m.on('click', () => openPlace(r.it.p, { date: selDate, uid: r.it.uid }));
    layers.stops.addLayer(m);
    prev = r.p;
  }
  void d;
}
function fitDay() {
  const { rows } = schedule(selDate, { fromNow: S.prefs.fromNow });
  const groups = dayGroups(rows);
  let g = groups.reduce((a, b) => (b.length > a.length ? b : a), groups[0] || []);
  if (selDate === todayStr()) { const live = rows.find((r) => r.isNow); if (live) g = groups.find((gr) => gr.includes(live)) || g; }
  const pts = g.map((r) => r.p);
  if (me && selDate === todayStr() && pts.length && km(me, pts[0]) < 30) pts.push(me);
  fitWgs(pts);
}
function drawMe() {
  layers.me.clearLayers();
  if (!me) return;
  const pos = disp(me.lat, me.lon);
  if (me.acc && me.acc < 2000) layers.me.addLayer(L.circle(pos, { radius: me.acc, color: '#2a7be4', weight: 1, opacity: 0.4, fillOpacity: 0.08, interactive: false }));
  layers.me.addLayer(L.marker(pos, { icon: L.divIcon({ className: '', html: `<div class="me">${heading != null ? `<div class="cone" style="--hd:${heading}deg"></div>` : ''}</div>`, iconSize: [18, 18], iconAnchor: [9, 9] }), zIndexOffset: 2000, interactive: false }));
}
function drawAll() { drawPins(); drawDay(); drawMe(); }

/* ---------------- location ---------------- */
function startGeo() {
  if (!('geolocation' in navigator)) return;
  navigator.geolocation.watchPosition((pos) => {
    const first = !me;
    me = { lat: pos.coords.latitude, lon: pos.coords.longitude, acc: pos.coords.accuracy, t: Date.now() };
    LS.set('tm.me', me);
    drawMe();
    if (follow) map.panTo(disp(me.lat, me.lon), { animate: true });
    if (first && selDate === todayStr()) { renderDay(); drawDay(); refineDay(selDate); }
  }, () => {}, { enableHighAccuracy: true, maximumAge: 10000, timeout: 30000 });
  const onOri = (e) => { if (e.alpha == null) return; const h = e.webkitCompassHeading ?? (360 - e.alpha); heading = Math.round(h); throttleMe(); };
  window.addEventListener('deviceorientationabsolute', onOri);
}
let meT = 0; function throttleMe() { const t = Date.now(); if (t - meT > 300) { meT = t; drawMe(); } }

/* ---------------- sheet ---------------- */
const sheet = () => $('#sheet');
let visible = 176;
function sheetH() { return sheet().getBoundingClientRect().height; }
function snaps() { const H = sheetH(); return { peek: Math.min(176, H), half: Math.round(Math.min(H, innerHeight * 0.52)), full: H }; }
function currentVisible() { return visible; }
function setVisible(v, animate = true) {
  const H = sheetH(); visible = Math.max(96, Math.min(H, v));
  sheet().classList.toggle('dragging', !animate);
  sheet().style.transform = `translateY(${H - visible}px)`;
  document.documentElement.style.setProperty('--peek', `${Math.min(visible, snaps().half)}px`);
  document.body.classList.toggle('sheet-full', visible > snaps().half + 20);
}
function snapTo(name) { setVisible(snaps()[name]); }
function initSheet() {
  let y0 = 0, v0 = 0, t0 = 0, dragging = false;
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
    setVisible(target);
  };
  for (const el of [$('#grip'), $('.tabs')]) { el.addEventListener('pointerdown', start); }
  window.addEventListener('pointermove', move); window.addEventListener('pointerup', end); window.addEventListener('pointercancel', end);
  window.addEventListener('resize', () => setVisible(visible, false));
  setVisible(176, false);
}
function showTab(name) {
  for (const b of $$('.tabs button')) b.setAttribute('aria-selected', String(b.dataset.tab === name));
  for (const p of $$('.pane')) p.hidden = p.id !== `pane-${name}`;
  if (name === 'places') renderPlaces();
  if (name === 'wallet') renderWallet();
  if (name === 'ask') renderAsk();
  if (visible < snaps().half - 10) snapTo('half');
  if (name === 'ask') snapTo('full');
}

/* ---------------- toast ---------------- */
let toastT; function toast(msg) { const t = $('#toast'); t.textContent = msg; t.classList.add('show'); clearTimeout(toastT); toastT = setTimeout(() => t.classList.remove('show'), 2600); }

/* ---------------- days bar ---------------- */
function renderDays() {
  const el = $('#days'); const today = todayStr();
  el.innerHTML = DATA.days.map((d) => {
    const dt = new Date(d.date + 'T12:00:00');
    return `<button class="day-chip ${d.date === today ? 'today' : ''}" role="tab" aria-selected="${d.date === selDate}" data-date="${d.date}" style="--chip:${CITY[d.city].hex}" aria-label="${dateLabel(d.date)}, ${CITY[d.city].name}">
      <span class="wd">${dt.toLocaleDateString('en-GB', { weekday: 'short' })}</span><span class="dn">${dt.getDate()}</span><span class="cd"></span></button>`;
  }).join('');
  for (const b of $$('.day-chip', el)) b.onclick = () => selectDay(b.dataset.date, true);
  $(`.day-chip[aria-selected="true"]`, el)?.scrollIntoView({ inline: 'center', block: 'nearest' });
}
function selectDay(date, fit) {
  selDate = date; selUid = null;
  document.documentElement.style.setProperty('--accent', CITY[dayObj(date).city].color);
  renderDays(); renderDay(); drawPins(); drawDay();
  showTab('day');
  if (fit) setTimeout(fitDay, 360);
  refineDay(date);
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
function renderDay() {
  const el = $('#pane-day'); const d = dayObj(selDate);
  const { rows } = schedule(selDate, { fromNow: S.prefs.fromNow });
  const act = rows.filter((r) => !r.skipped);
  const lates = act.filter((r) => r.late > 4);
  const walkKm = act.reduce((s, r) => s + (r.leg?.mode === 'walk' ? r.leg.km : 0), 0);
  const isToday = selDate === todayStr();
  let html = `<div class="day-head"><div><h2>${esc(d.title)}</h2><div class="sub">${dateLabel(selDate)}, ${CITY[d.city].name}. ${act.length} stops, ${fmtKm(walkKm)} on foot</div></div></div>
  <div class="day-actions">
    <button class="btn small" id="b-opt"><svg><use href="#i-route"/></svg>Optimize</button>
    ${isToday ? `<button class="btn small ${S.prefs.fromNow ? 'accent' : ''}" id="b-now">From now</button>` : ''}
    <button class="btn small" id="b-add"><svg><use href="#i-plus"/></svg>Add place</button>
    <button class="btn small ghost" id="b-reset">Reset day</button>
  </div>`;
  if (lates.length) html += `<div class="warnbar">${lates.map((r) => `<div><b>${Math.round(r.late)} min late</b> for ${esc(r.p.n)} at ${r.it.t}</div>`).join('')}<button class="btn small accent" id="b-fit">Make it fit</button></div>`;
  html += '<div class="line">';
  let n = 0;
  rows.forEach((r, i) => {
    if (r.skipped) {
      html += stopHtml(r, '', i === rows.length - 1); return;
    }
    n++;
    if (r.leg && (r.leg.km > 0.03 || r.leg.scheduled)) html += legHtml(r);
    if (r.isNow && r.fromMe) html += `<div class="now-row"><span>${fmtT(nowMin())}</span><span class="rail"><span></span></span><span style="padding-left:8px">You are here</span></div>`;
    html += stopHtml(r, n, i === rows.length - 1);
  });
  html += '</div>';
  el.innerHTML = html;
  $('#b-opt').onclick = () => { const r = optimizeDay(selDate, { fromNow: S.prefs.fromNow }); toast(r.changed ? `New order saves about ${r.saved} min` : 'Already the best order'); renderDay(); drawDay(); refineDay(selDate); };
  if ($('#b-now')) $('#b-now').onclick = () => { S.prefs.fromNow = !S.prefs.fromNow; save(); renderDay(); drawDay(); refineDay(selDate); };
  $('#b-add').onclick = () => showTab('places');
  if ($('#b-fit')) $('#b-fit').onclick = () => { const ch = makeFit(selDate); toast(ch.length ? `Skipped ${ch.join(', ')}` : 'Nothing flexible left to skip'); renderDay(); drawDay(); refineDay(selDate); };
  $('#b-reset').onclick = () => { if (!confirm('Reset this day to the original plan?')) return; const f = freshState(); S.days[selDate] = f.days[selDate]; save(); renderDay(); drawDay(); };
  for (const b of $$('.stop .body', el)) b.onclick = () => { const it = S.days[selDate].find((x) => x.uid === b.dataset.uid); selUid = it.uid; drawDay(); openPlace(it.p, { date: selDate, uid: it.uid }); };
  for (const b of $$('.leg .info', el)) b.onclick = () => openLeg(selDate, b.dataset.leg);
  for (const b of $$('.stop .chk', el)) b.onclick = (e) => { e.stopPropagation(); const it = S.days[selDate].find((x) => x.uid === b.dataset.uid); it.done = !it.done; save(); renderDay(); drawDay(); };
}
function stopHtml(r, n, last) {
  const it = r.it, p = r.p;
  const cls = ['stop', it.f ? 'fixed' : '', it.o ? 'opt' : '', it.skip ? 'skip' : '', it.done ? 'done' : '', r.past ? 'past' : '', last ? 'last' : ''].join(' ');
  const time = r.skipped ? '' : r.past ? (it.t || '') : fmtT(r.start);
  const sub = r.skipped ? '' : (it.d ? `${fmtMin(it.d)}` : '');
  const meta = [];
  if (it.x) meta.push(esc(it.x));
  if (r.late > 4) meta.push(`<span class="late">${Math.round(r.late)} min late</span>`);
  else if (r.wait > 9 && !r.it.done) meta.push(`<span class="wait">${Math.round(r.wait)} min spare</span>`);
  return `<div class="${cls}"><span class="time">${time}<small>${sub}</small></span><span class="rail"><span class="dot">${r.skipped ? '' : n}</span></span>
    <button class="body" data-uid="${it.uid}"><span class="name">${esc(p.n)}${it.f ? '<svg><use href="#i-lock"/></svg>' : ''}</span>${meta.length ? `<span class="meta">${meta.join('. ')}</span>` : ''}</button>
    <button class="chk" data-uid="${it.uid}" aria-label="${it.done ? 'Mark not done' : 'Mark done'}"><svg><use href="#i-check"/></svg></button></div>`;
}
function legHtml(r) {
  const L_ = r.leg, m = MODE[L_.mode] || MODE.transit;
  const text = L_.scheduled ? `${m.label}${L_.mode !== 'flight' ? `, ${fmtKm(L_.km)}` : ''}` : `${fmtMin(L_.min)} ${m.label}, ${fmtKm(L_.km)}`;
  const go = L_.mode === 'flight' ? '' : `<a class="go" href="${goUrl(r.p, L_.mode)}" target="_blank" rel="noopener">Go</a>`;
  return `<div class="leg ${L_.mode === 'walk' ? 'walk' : ''}"><span></span><span class="rail"></span><button class="info" data-leg="${r.it.uid}" aria-label="Change how to get to ${esc(r.p.n)}"><svg><use href="#${m.icon}"/></svg>${text}<svg class="chev"><use href="#i-down"/></svg></button>${go}</div>`;
}

/* ---------------- place card ---------------- */
function openCard(html) { const c = $('#detail'); c.innerHTML = `<div class="grab"></div>${html}`; c.hidden = false; $('#overlay').hidden = false; c.scrollTop = 0; }
function closeCard() { $('#detail').hidden = true; $('#overlay').hidden = true; layers.temp && 0; }
function openPlace(id, ctx) {
  const p = P(id); if (!p) return;
  const it = ctx ? S.days[ctx.date].find((x) => x.uid === ctx.uid) : null;
  const dist = me ? km(me, p) : null;
  const est = me ? estimateLeg(me, p, null, p.c) : null;
  const tags = [`<span class="tag c" style="background:${CITY[p.c].hex}">${CITY[p.c].name}</span>`, `<span class="tag">${CAT[p.cat] || p.cat}</span>`, ...(p.tags || []).map((t) => `<span class="tag">${esc({ spooky: 'Spooky', view: 'View', beer: 'Craft beer', bib: 'Bib Gourmand', michelin: 'Michelin', booked: 'Booked' }[t] || t)}</span>`)];
  if (p.approx) tags.push('<span class="tag">Approximate pin</span>');
  const kv = [];
  if (p.book) kv.push(`<div><span>Booking</span>${esc(p.book)}</div>`);
  if (p.addr) kv.push(`<div><span>Address</span>${esc(p.addr)}</div>`);
  if (p.open) kv.push(`<div><span>Opens</span>${esc(p.open)}</div>`);
  if (it?.x) kv.push(`<div><span>Plan note</span>${esc(it.x)}</div>`);
  let html = `<h3>${esc(p.n)}</h3>${p.zh ? `<div class="zhname zh">${esc(p.zh)}</div>` : ''}<div class="tagrow">${tags.join('')}</div>
    ${p.note ? `<p>${esc(p.note)}</p>` : ''}<div class="kv">${kv.join('')}</div>
    ${dist != null ? `<div class="route-box" id="rb">From you: ${fmtKm(dist)}${est?.min ? `, about ${fmtMin(est.min)} by ${MODE[est.mode].label}` : ''}</div>` : ''}
    <div class="actions">
      <a class="btn accent" href="${goUrl(p, est?.mode || 'walk')}" target="_blank" rel="noopener"><svg><use href="#i-nav"/></svg>Go</a>
      <button class="btn" id="c-route"><svg><use href="#i-route"/></svg>Route here</button>
      ${p.zh ? '<button class="btn" id="c-driver">Driver card</button>' : ''}
      ${p.tel ? `<a class="btn" href="tel:${esc(p.tel.replace(/[^+\d]/g, ''))}"><svg><use href="#i-phone"/></svg>Call</a>` : ''}
      <button class="btn" id="c-map">Show on map</button>
    </div>`;
  if (it) {
    html += `<div class="edit-row">
      <label>Time <input type="time" id="e-t" value="${it.t || ''}"></label>
      <label>Minutes <input type="number" id="e-d" min="0" step="5" value="${it.d || 0}"></label>
      <button class="btn small ${it.f ? 'accent' : ''}" id="e-f"><svg><use href="#i-lock"/></svg>${it.f ? 'Fixed time' : 'Flexible'}</button>
      <button class="btn small" id="e-up" aria-label="Move earlier"><svg><use href="#i-up"/></svg></button>
      <button class="btn small" id="e-dn" aria-label="Move later"><svg><use href="#i-down"/></svg></button>
      <button class="btn small" id="e-skip">${it.skip ? 'Include again' : 'Skip'}</button>
      <button class="btn small ghost" id="e-del">Remove</button>
    </div>`;
  } else {
    html += `<div class="edit-row"><label>Add to <select id="a-day" class="btn small">${DATA.days.map((d) => `<option value="${d.date}" ${d.date === selDate ? 'selected' : ''}>${dateLabel(d.date)}</option>`).join('')}</select></label>
      <button class="btn small accent" id="a-add"><svg><use href="#i-plus"/></svg>Add</button></div>`;
  }
  openCard(html);
  $('#c-map').onclick = () => { closeCard(); flyToWgs(p.lat, p.lon, 17); };
  $('#c-route').onclick = () => routeFromMe(p);
  if ($('#c-driver')) $('#c-driver').onclick = () => openDriver(p);
  if (it) {
    const upd = () => { save(); renderDay(); drawDay(); refineDay(ctx.date); };
    $('#e-t').onchange = (e) => { it.t = e.target.value || undefined; upd(); };
    $('#e-d').onchange = (e) => { it.d = Math.max(0, +e.target.value || 0); upd(); };
    $('#e-f').onclick = () => { it.f = it.f ? 0 : 1; if (it.f && !it.t) { const r = schedule(ctx.date).rows.find((x) => x.it.uid === it.uid); it.t = fmtT(r?.start ?? 600); } upd(); openPlace(id, ctx); };
    const mv = (dir) => { const arr = S.days[ctx.date]; const i = arr.indexOf(it), j = i + dir; if (j < 0 || j >= arr.length) return; [arr[i], arr[j]] = [arr[j], arr[i]]; upd(); };
    $('#e-up').onclick = () => mv(-1); $('#e-dn').onclick = () => mv(1);
    $('#e-skip').onclick = () => { it.skip = !it.skip; upd(); openPlace(id, ctx); };
    $('#e-del').onclick = () => { S.days[ctx.date] = S.days[ctx.date].filter((x) => x !== it); upd(); closeCard(); };
  } else {
    $('#a-add').onclick = () => {
      if (POI[id] && !S.places[id]) { const { kind, ...keep } = POI[id]; S.places[id] = { ...keep, custom: 1 }; }
      const date = $('#a-day').value; const item = { p: id, d: p.cat === 'eat' ? 60 : p.cat === 'drink' ? 45 : 30, uid: newUid() };
      const at = bestInsertIndex(date, item); S.days[date].splice(at, 0, item); save();
      closeCard(); selectDay(date, false); toast(`Added to ${dateLabel(date)} as stop ${at + 1}`);
    };
  }
}
async function routeFromMe(p) {
  if (!me) { toast('Waiting for your location'); return; }
  const k = km(me, p); const prof = k <= 2.5 ? 'foot' : 'car';
  $('#rb') && ($('#rb').textContent = 'Finding a route');
  const r = await fetchRoute(prof, me, p);
  layers.temp.clearLayers();
  const pts = r ? r.g.map(([a, b]) => disp(a, b)) : [disp(me.lat, me.lon), disp(p.lat, p.lon)];
  layers.temp.addLayer(L.polyline(pts, { color: '#fff', weight: 9, opacity: 0.9 }));
  layers.temp.addLayer(L.polyline(pts, { color: '#2a7be4', weight: 5, opacity: 1, dashArray: prof === 'car' ? '8 8' : null }));
  const mins = r ? (prof === 'foot' ? r.min : r.min * 1.25 + 6) : null;
  closeCard();
  map.fitBounds(L.latLngBounds(pts), { paddingTopLeft: [32, 100], paddingBottomRight: [72, Math.min(visible, innerHeight * 0.5) + 24] });
  toast(r ? `${fmtMin(mins)} by ${prof === 'foot' ? 'foot' : 'taxi'}, ${fmtKm(r.km)}` : 'No road route offline, showing a straight line');
}
function openDriver(p) {
  const el = $('#driver');
  el.innerHTML = `<div class="small">Please take us to</div><div class="big zh">${esc(p.zh)}</div><div class="small">${esc(p.n)}${p.addr ? `<br>${esc(p.addr)}` : ''}</div><button class="btn" id="d-close">Close</button>`;
  el.hidden = false; $('#d-close').onclick = () => { el.hidden = true; };
  closeCard();
}

/* ---------------- places pane ---------------- */
let pFilter = { q: '', c: null, cat: null };
function renderPlaces() {
  const el = $('#pane-places');
  if (!el.dataset.ready) {
    el.innerHTML = `<div class="search"><input id="p-q" type="search" placeholder="Search your places" autocomplete="off">
      <div class="chips" id="p-chips"></div></div><div id="p-list"></div>`;
    $('#p-q').oninput = (e) => { pFilter.q = e.target.value.toLowerCase(); renderPlaceList(); };
    el.dataset.ready = 1;
  }
  const chips = [
    ...Object.entries(CITY).map(([k, c]) => ({ k: 'c', v: k, label: c.name, color: c.hex })),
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
  if (pFilter.q) list = list.filter((x) => `${x.p.n} ${x.p.zh || ''} ${x.p.note || ''} ${(x.p.tags || []).join(' ')}`.toLowerCase().includes(pFilter.q));
  const order = Object.keys(CITY);
  list.sort((a, b) => (a.dist != null && b.dist != null ? a.dist - b.dist : order.indexOf(a.p.c) - order.indexOf(b.p.c)));
  $('#p-list').innerHTML = list.map(({ id, p, dist }) => `<button class="prow" data-id="${id}"><i style="--c:${CITY[p.c].hex}"></i><span><div class="n">${esc(p.n)}</div><div class="s">${CAT[p.cat] || ''}${p.note ? `, ${esc(p.note.slice(0, 60))}${p.note.length > 60 ? '...' : ''}` : ''}</div></span><span class="d">${dist != null ? fmtKm(dist) : ''}</span></button>`).join('') || '<p class="ask-empty">No places match</p>';
  for (const b of $$('#p-list .prow')) b.onclick = () => openPlace(b.dataset.id);
}

/* ---------------- wallet ---------------- */
function renderWallet() {
  const el = $('#pane-wallet'); const W = DATA.wallet;
  const tickets = W.filter((w) => w.qr).map((w) => `<div class="ticket"><div class="t-main"><div class="t-title">${esc(w.title)}</div><div class="t-when">${esc(w.when)}</div><div class="t-when">${esc(w.where || '')}</div>
    <div class="t-code">Order <b>${esc(w.ref)}</b><br>Code <b>${esc(w.code)}</b></div><div class="t-when">${esc(w.paid ? `Paid ${w.paid}` : '')}</div></div>
    <div class="t-qr"><img alt="QR code ${esc(w.code)}" src="${DATA.qr[w.qr]}"></div></div>`).join('');
  const row = (w) => `<div class="wrow"><div class="a">${esc(w.title)}</div><div class="b">${esc(w.when || '')}</div><div class="c ${/NOT BOOKED/.test(w.ref) ? 'alert' : ''}">${esc(w.ref)}${w.note ? `. ${esc(w.note)}` : ''}</div>${w.tel ? `<a class="b" href="tel:${esc(w.tel.replace(/[^+\d]/g, ''))}">${esc(w.tel)}</a>` : ''}</div>`;
  const grp = (pre) => W.filter((w) => !w.qr && w.k.startsWith(pre)).map(row).join('');
  el.innerHTML = `${tickets}<div class="section-h">To do</div>${grp('t')}<div class="section-h">Flights</div>${grp('f')}<div class="section-h">Hotels</div>${grp('h')}<div class="section-h">Reservations</div>${grp('r')}`;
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
      <div><span>App</span><button class="btn small" id="s-upd">Check for update</button> <button class="btn small ghost" id="s-lock">Lock</button></div>
    </div>`);
  for (const b of $$('[data-theme]', $('#detail'))) b.onclick = () => { S.prefs.theme = b.dataset.theme; save(); applyTheme(); openSettings(); };
  $('#s-off').onclick = saveOffline;
  $('#s-ai').onclick = () => { closeCard(); showTab('ask'); renderAsk(true); };
  $('#s-exp').onclick = () => { const a = document.createElement('a'); a.href = URL.createObjectURL(new Blob([JSON.stringify(S, null, 1)], { type: 'application/json' })); a.download = `trip-plan-${todayStr()}.json`; a.click(); };
  $('#s-reset').onclick = () => { if (confirm('Reset every day to the original plan?')) { S = freshState(); save(); closeCard(); selectDay(selDate, true); } };
  $('#s-upd').onclick = async () => { const r = await navigator.serviceWorker?.getRegistration(); await r?.update(); toast('Checked. Reload to use the newest version'); };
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

/* ---------------- leg modes + turn-by-turn ---------------- */
const LEG_OPTS = [['walk', 'Walk'], ['taxi', 'Taxi / DiDi'], ['metro', 'Metro'], ['bus', 'Bus'], ['train', 'Train'], ['ferry', 'Ferry']];
const appName = (p) => (inMainland(p.lat, p.lon) || ['gz', 'sz'].includes(p.c) ? 'Amap' : 'Google Maps');
function openLeg(date, uid) {
  const r = schedule(date, { fromNow: S.prefs.fromNow }).rows.find((x) => x.it.uid === uid);
  if (!r?.leg || !r.from) return;
  const it = r.it, cur = r.leg.mode;
  const opts = LEG_OPTS.filter(([m]) => !['train', 'ferry'].includes(m) || cur === m || it.via === m).map(([m, label]) => {
    const e = estimateLeg(r.from, r.p, m, r.p.c);
    const t = e.scheduled ? 'timetable' : fmtMin(e.min);
    return `<button class="mode-opt ${m === cur ? 'on' : ''}" data-m="${m}"><svg><use href="#${MODE[m].icon}"/></svg><span>${label}</span><b>${t}</b></button>`;
  }).join('');
  const fromName = r.fromMe ? 'your location' : esc(r.from.n);
  const transit = cur === 'metro' || cur === 'bus';
  openCard(`<h3>To ${esc(r.p.n)}</h3><div class="sub">From ${fromName}, ${fmtKm(km(r.from, r.p))} away</div>
    <div class="mode-grid">${opts}</div>
    <div class="actions"><a class="btn accent" href="${goUrl(r.p, cur)}" target="_blank" rel="noopener"><svg><use href="#i-nav"/></svg>${transit ? 'Lines and times' : 'Navigate'} in ${appName(r.p)}</a>
    <button class="btn" id="l-show">Show on map</button></div>
    <div id="l-steps" class="steps">${['walk', 'taxi'].includes(cur) ? '<div class="muted">Loading turn-by-turn</div>' : `<div class="muted">${transit ? `Which line, which exit and live departures open in ${appName(r.p)}, preset to ${cur === 'metro' ? 'public transport' : 'bus'}.` : 'Follow the booked departure.'}</div>`}</div>`);
  for (const b of $$('.mode-opt', $('#detail'))) b.onclick = () => {
    it.via = b.dataset.m; save(); renderDay(); drawDay(); refineDay(date); openLeg(date, uid);
  };
  $('#l-show').onclick = () => { closeCard(); fitWgs([r.from, r.p]); };
  if (['walk', 'taxi'].includes(cur)) loadSteps(cur === 'walk' ? 'foot' : 'car', r.from, r.p);
}
const DIRS = { left: 'left', right: 'right', 'slight left': 'slightly left', 'slight right': 'slightly right', 'sharp left': 'sharp left', 'sharp right': 'sharp right', straight: 'straight', uturn: 'a U-turn' };
function stepText(st) {
  const mv = st.maneuver || {}, on = st.name ? ` onto ${st.name}` : '', dir = DIRS[mv.modifier] || '';
  switch (mv.type) {
    case 'depart': return `Head out${st.name ? ` on ${st.name}` : ''}`;
    case 'arrive': return 'Arrive';
    case 'roundabout': case 'rotary': return `At the roundabout take exit ${mv.exit || 1}${on}`;
    case 'new name': case 'continue': return `Continue${dir && dir !== 'straight' ? ` ${dir}` : ''}${on}`;
    case 'fork': return `Keep ${dir || 'ahead'}${on}`;
    case 'merge': case 'on ramp': case 'off ramp': return `${mv.type === 'merge' ? 'Merge' : 'Take the ramp'}${dir ? ` ${dir}` : ''}${on}`;
    case 'end of road': return `At the end of the road turn ${dir}${on}`;
    default: return dir === 'straight' ? `Go straight${on}` : dir === 'a U-turn' ? `Make a U-turn${on}` : `Turn ${dir}${on}`;
  }
}
async function loadSteps(profile, a, b) {
  const base = profile === 'foot' ? 'https://routing.openstreetmap.de/routed-foot/route/v1/foot/' : 'https://routing.openstreetmap.de/routed-car/route/v1/driving/';
  try {
    const j = await (await fetch(`${base}${a.lon},${a.lat};${b.lon},${b.lat}?overview=false&steps=true`)).json();
    const steps = (j.routes?.[0]?.legs?.[0]?.steps || []).filter((st, i, arr) => st.distance > 4 || i === arr.length - 1);
    if (!steps.length) throw new Error('none');
    const rt = j.routes[0], mins = profile === 'foot' ? rt.duration / 60 : rt.duration / 60 * 1.25 + 6;
    if (!$('#l-steps')) return;
    $('#l-steps').innerHTML = `<div class="steps-head">${fmtMin(mins)}, ${fmtKm(rt.distance / 1000)} ${profile === 'foot' ? 'on foot' : 'by road'}</div><ol>${steps.map((st) => `<li><span>${esc(stepText(st))}</span>${st.distance > 4 ? `<small>${fmtKm(st.distance / 1000)}</small>` : ''}</li>`).join('')}</ol>`;
  } catch { if ($('#l-steps')) $('#l-steps').innerHTML = '<div class="muted">Turn-by-turn needs a connection. The line on the map still shows the way.</div>'; }
}

/* ---------------- nearby: shops, food, services ---------------- */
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
  if (lon < 60) return 'ist';
  if (inPoly(lon, lat, HK_POLY)) return 'hk';
  if (lon > MO_BOX[0] && lon < MO_BOX[2] && lat > MO_BOX[1] && lat < MO_BOX[3]) return 'mo';
  return lon > 113.72 ? 'sz' : 'gz';
}
function openNearby() {
  const useMe = me && map.getBounds().contains(disp(me.lat, me.lon));
  const [lat, lon] = useMe ? [me.lat, me.lon] : centerWgs(); const cn = inMainland(lat, lon);
  openCard(`<h3>Nearby</h3><div class="sub">${useMe ? 'Around you.' : 'Around the middle of the map.'} Move the map ${useMe ? 'so you are off screen' : 'first'} to search somewhere else.</div>
    <div class="mode-grid">${NEAR.map(([k, label, , , col]) => `<button class="mode-opt near-opt" data-k="${k}"><span class="sw" style="background:${col}"></span><span>${label}</span></button>`).join('')}</div>
    ${cn ? '<p class="muted">Mainland China: OpenStreetMap lists only part of the shops here, so every search also offers the full list in Amap.</p>' : ''}
    ${layers.near.getLayers().length ? '<div class="actions"><button class="btn" id="n-clear">Clear nearby pins</button></div>' : ''}`);
  for (const b of $$('.near-opt', $('#detail'))) b.onclick = () => searchNearby(b.dataset.k, lat, lon);
  if ($('#n-clear')) $('#n-clear').onclick = () => { layers.near.clearLayers(); closeCard(); };
}
function amapMore(label, url) {
  document.querySelector('.amap-more')?.remove();
  const a = document.createElement('a'); a.href = url; a.target = '_blank'; a.rel = 'noopener'; a.className = 'btn small accent amap-more'; a.textContent = `All ${label.toLowerCase()} in Amap`;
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
async function searchNearby(k, lat, lon) {
  const [, label, phrases, zh, col] = NEAR.find((x) => x[0] === k);
  const cn = inMainland(lat, lon), city = cityAt(lat, lon);
  const [glat, glon] = wgs2gcj(lat, lon);
  const amapUrl = `https://uri.amap.com/search?keyword=${encodeURIComponent(zh)}&center=${glon},${glat}&radius=1500&src=tripline&callnative=1`;
  const radius = Math.round(Math.min(2500, Math.max(500, 700 * 2 ** (16 - map.getZoom()))));
  closeCard(); toast(`Looking for ${label.toLowerCase()} nearby`);
  const els = await nearbyPlaces(phrases, lat, lon, radius);
  layers.near.clearLayers();
  if (!els) { toast(cn ? 'Map search is unreachable. Use Amap' : 'Nearby search needs a connection'); if (cn) amapMore(label, amapUrl); return; }
  const here = { lat, lon };
  const list = els.map((e) => ({ e, la: +e.lat, lo: +e.lon })).filter((x) => km(here, { lat: x.la, lon: x.lo }) * 1000 <= radius * 1.45)
    .sort((x, y) => km(here, { lat: x.la, lon: x.lo }) - km(here, { lat: y.la, lon: y.lo })).slice(0, 60);
  for (const { e, la, lo } of list) {
    const t = e.extratags || {}, nd = e.namedetails || {};
    const name = nd['name:en'] || e.name || nd.name || label;
    const id = `poi_${e.osm_type[0]}${e.osm_id}`;
    const note = [t.cuisine && t.cuisine.replace(/[;_]/g, ', '), t.brand && t.brand !== name && t.brand, t.opening_hours && `Hours: ${t.opening_hours}`].filter(Boolean).join('. ');
    POI[id] = { n: name, zh: nd['name:zh'] || (cn || city === 'hk' || city === 'mo' ? nd.name : undefined), c: city, cat: ['cafe', 'food'].includes(k) ? 'eat' : k === 'bar' ? 'drink' : k === 'metro' ? 'move' : 'see', lat: la, lon: lo, note, addr: e.display_name?.split(',').slice(1, 3).join(',').trim(), tel: t.phone || t['contact:phone'], kind: label };
    const m = L.circleMarker(disp(la, lo), { radius: 7, color: '#fff', weight: 2, fillColor: col, fillOpacity: 1 });
    m.bindTooltip(esc(name), { direction: 'top', offset: [0, -6] }); m.on('click', () => openPlace(id));
    layers.near.addLayer(m);
  }
  const n = list.length;
  if (!n) { toast(`No ${label.toLowerCase()} mapped within ${fmtKm(radius / 1000)}${cn ? '. Try Amap' : ''}`); if (cn) amapMore(label, amapUrl); return; }
  toast(`${n} ${label.toLowerCase()} spots within ${fmtKm(radius / 1000)}. Tap a dot`);
  if (cn) amapMore(label, amapUrl);
}

/* ---------------- assistant ---------------- */
import('./assistant.js').then((m) => { window.TL_ASSIST = m; }).catch(() => {});
function renderAsk(forceSetup) { if (window.TL_ASSIST) window.TL_ASSIST.render($('#pane-ask'), API, forceSetup); else $('#pane-ask').innerHTML = '<p class="ask-empty">Loading</p>'; }
const API = {
  get data() { return DATA; }, get state() { return S; }, get me() { return me; }, get selDate() { return selDate; },
  P, allPlaces, schedule, optimizeDay, makeFit, bestInsertIndex, estimateLeg, fetchRoute, km, fmtT, tmin, todayStr, nowMin, dateLabel, CITY, CAT,
  save, newUid, freshState,
  refresh(date) { if (date) selDate = date; renderDays(); renderDay(); drawPins(); drawDay(); if (date) refineDay(date); },
  focusPlace(id) { const p = P(id); if (p) flyToWgs(p.lat, p.lon, 16); },
  focusDay(date) { selectDay(date, true); },
  setState(s) { S = s; save(); },
  goUrl,
};

/* ---------------- boot ---------------- */
async function boot() {
  if ('serviceWorker' in navigator) navigator.serviceWorker.register('sw.js').catch(() => {});
  DATA = await unlock();
  S = loadState(); applyTheme();
  me = LS.get('tm.me', null); if (me && Date.now() - me.t > 6 * 3600e3) me = null;
  initMap(); initSheet();
  const t = todayStr();
  const first = DATA.days[0].date, last = DATA.days[DATA.days.length - 1].date;
  const start = DATA.days.find((d) => d.date === t) ? t : t < first ? first : last;
  selectDay(start, true);
  startGeo();
  for (const b of $$('.tabs button')) b.onclick = () => showTab(b.dataset.tab);
  $('#overlay').onclick = closeCard;
  $('#btn-settings').onclick = openSettings;
  $('#btn-near').onclick = openNearby;
  $('#btn-fit').onclick = () => { layers.temp.clearLayers(); fitDay(); };
  $('#btn-locate').onclick = () => {
    if (!me) { toast('Waiting for your location'); return; }
    follow = !follow; $('#btn-locate').classList.toggle('on', follow);
    if (follow) flyToWgs(me.lat, me.lon, 16);
  };
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') { closeCard(); $('#driver').hidden = true; } });
  setInterval(() => { if (selDate === todayStr() && S.prefs.fromNow) { renderDay(); drawDay(); } }, 60000);
}
boot();
window.TL = API;
