/* Offline public transport: finds lines, changes and exits on the built-in network of each city. Pure functions, no DOM. */
const WAIT = { metro: 3, train: 6, tram: 4, ferry: 9 };        // average wait at the platform, minutes
const CHANGE = 4;                                              // extra weight per boarding, so one-seat rides win close calls
const walkMin = (d) => d * 1.3 / 4.6 * 60;

export function km(a, b) {
  const p = Math.PI / 180, x = Math.sin((b.lat - a.lat) * p / 2) ** 2 + Math.cos(a.lat * p) * Math.cos(b.lat * p) * Math.sin((b.lon - a.lon) * p / 2) ** 2;
  return 12742 * Math.asin(Math.sqrt(x));
}
function hopMin(mode, d) {
  if (mode === 'ferry') return d / 17 * 60 + 5;
  if (mode === 'tram') return d * 1.15 / 19 * 60 + 0.6;
  return d * 1.12 / Math.min(90, 40 + 8 * d) * 60 + 0.5;
}
class Heap {
  constructor() { this.a = []; }
  push(k, v) { const a = this.a; a.push([k, v]); let i = a.length - 1; while (i) { const p = (i - 1) >> 1; if (a[p][0] <= a[i][0]) break; [a[p], a[i]] = [a[i], a[p]]; i = p; } }
  pop() { const a = this.a, top = a[0], x = a.pop(); if (a.length) { a[0] = x; let i = 0; for (;;) { let c = 2 * i + 1; if (c >= a.length) break; if (c + 1 < a.length && a[c + 1][0] < a[c][0]) c++; if (a[i][0] <= a[c][0]) break; [a[c], a[i]] = [a[i], a[c]]; i = c; } } return top; }
  get size() { return this.a.length; }
}

// which shore a point is on, so nobody is told to walk across Victoria Harbour or the Bosphorus
const SHORE = {
  hk: (p) => p.lon > 114.1 && p.lat < (p.lon < 114.185 ? 22.2905 : 22.298),
  ist: (p) => p.lon > (p.lat < 41.032 ? 29 : 29.02 + (p.lat - 41.032) * 0.6),
};

export function createTransit(data) {
  const nets = {};
  for (const [city, n] of Object.entries(data || {})) {
    const st = n.st.map(([en, zh, lat, lon]) => ({ en, zh, lat, lon }));
    const on = st.map(() => []); n.ln.forEach((l, li) => l.s.forEach((s, i) => on[s].push([li, i])));
    const wk = st.map(() => []); for (const [a, b, d] of n.wk) { wk[a].push([b, d]); wk[b].push([a, d]); }
    // each exit belongs to its closest station
    const ex = st.map(() => []);
    for (const [lat, lon, ref] of n.ex) { let bi = -1, bd = 0.6; st.forEach((s, i) => { if (Math.abs(s.lat - lat) > 0.006 || !on[i].some(([li]) => n.ln[li].m !== 'tram')) return; const d = km(s, { lat, lon }); if (d < bd) { bd = d; bi = i; } }); if (bi >= 0) ex[bi].push({ lat, lon, ref }); }
    const shore = SHORE[city] || (() => false); st.forEach((s) => { s.sh = shore(s); });
    nets[city] = { st, ln: n.ln, on, wk, ex, shore };
  }

  function near(net, p, only) {
    const c = [], sh = net.shore(p);
    net.st.forEach((s, i) => { if (s.sh !== sh) return; if (only && !net.on[i].some(([li]) => only.includes(net.ln[li].m))) return; const d = km(p, s); if (d < 4) c.push([i, d]); });
    c.sort((a, b) => a[1] - b[1]);
    const close = c.filter((x) => x[1] <= 1.6).slice(0, 14);
    return close.length ? close : c.slice(0, 2);
  }
  // Dijkstra over "standing in station s" (s) and "aboard line l at its i-th stop" (key N + ...)
  function search(net, from, to, { ban = new Set(), only = null, change = CHANGE, ww = 1 } = {}) {
    const N = net.st.length, off = []; let k = N; net.ln.forEach((l) => { off.push(k); k += l.s.length; });
    const dist = new Float64Array(k).fill(Infinity), prev = new Int32Array(k).fill(-1), h = new Heap();
    const start = new Map(near(net, from, only)), end = new Map(near(net, to, only));
    for (const [s, d] of start) { const c = walkMin(d) * ww; dist[s] = c; h.push(c, s); }
    const relax = (u, v, c) => { if (dist[u] + c < dist[v] - 1e-9) { dist[v] = dist[u] + c; prev[v] = u; h.push(dist[v], v); } };
    const lineOf = (u) => { let l = off.length - 1; while (off[l] > u) l--; return l; };
    while (h.size) {
      const [d, u] = h.pop(); if (d > dist[u] + 1e-9) continue;
      if (u < N) {
        for (const [li, i] of net.on[u]) { const l = net.ln[li]; if (ban.has(l.n) || (only && !only.includes(l.m))) continue; relax(u, off[li] + i, WAIT[l.m] + change + (l.n === 'Airport Express' ? 12 : 0)); }
        for (const [v, dk] of net.wk[u]) relax(u, v, walkMin(dk) * ww + 1);
      } else {
        const li = lineOf(u), l = net.ln[li], i = u - off[li], n = l.s.length;
        relax(u, l.s[i], l.m === 'metro' || l.m === 'train' ? 1.5 : 0.3);
        for (const j of [i - 1, i + 1]) { const q = l.l ? (j + n) % n : j; if (q < 0 || q >= n) continue; relax(u, off[li] + q, hopMin(l.m, km(net.st[l.s[i]], net.st[l.s[q]]))); }
      }
    }
    let best = -1, bc = Infinity; for (const [s, d] of end) { const c = dist[s] + walkMin(d) * ww; if (c < bc && prev[s] >= 0) { bc = c; best = s; } }
    if (best < 0) return null;
    const path = []; for (let u = best; u >= 0; u = prev[u]) path.unshift(u);
    return build(net, path, { from, to, start, end, off, lineOf, N });
  }
  function exitFor(net, s, p) { let b = null, bd = Infinity; for (const e of net.ex[s]) { const d = km(e, p); if (d < bd) { bd = d; b = e; } } return b; }
  function build(net, path, { from, to, start, end, off, lineOf, N }) {
    const legs = []; let i = 0;
    const walk = (d, toName, extra = {}) => { const m = Math.max(1, Math.round(walkMin(d))); legs.push({ k: 'walk', km: d, min: m, to: toName, ...extra }); };
    const first = path[0]; const inn = exitFor(net, first, from);
    if (start.get(first) > 0.04) walk(start.get(first), net.st[first].en, { zh: net.st[first].zh, exitIn: inn?.ref, a: from, b: inn || net.st[first] });
    while (i < path.length) {
      const u = path[i];
      if (u < N) { const v = path[i + 1]; if (v != null && v < N) { const d = net.wk[u].find((w) => w[0] === v)[1]; walk(d, net.st[v].en, { zh: net.st[v].zh, change: 1, a: net.st[u], b: net.st[v] }); } i++; continue; }
      const li = lineOf(u), l = net.ln[li]; let j = i; while (j + 1 < path.length && path[j + 1] >= N) j++;
      const idx = path.slice(i, j + 1).map((x) => x - off[li]);
      if (idx.length > 1) {
        const n = l.s.length, fwd = (idx[0] + 1) % n === idx[1] && !(n === 2 && idx[1] === 0);
        const st = idx.map((q) => net.st[l.s[q]]); let min = 0; for (let q = 1; q < st.length; q++) min += hopMin(l.m, km(st[q - 1], st[q]));
        const t = l.t?.[idx[0]];
        legs.push({ k: 'ride', line: l.n, zhLine: l.z, color: l.c, mode: l.m, from: st[0], to: st[st.length - 1], stops: st, n: st.length - 1, min: Math.max(1, Math.round(min)), wait: WAIT[l.m],
          toward: l.l ? null : net.st[l.s[fwd ? n - 1 : 0]], next: st[1], loop: !!l.l, first: t && (fwd ? t[0] : t[2]) || null, last: t && (fwd ? t[1] : t[3]) || null });
      }
      i = j + 1;
    }
    const lastS = path[path.length - 1], byRail = ['metro', 'train'].includes(legs[legs.length - 1]?.mode), out = byRail ? exitFor(net, lastS, to) : null;
    if (end.get(lastS) > 0.04) walk(out ? Math.min(end.get(lastS), km(out, to) + 0.05) : end.get(lastS), null, { exitOut: out?.ref, station: net.st[lastS].en, a: out || net.st[lastS], b: to });
    const rides = legs.filter((l) => l.k === 'ride'); if (!rides.length) return null;
    const min = Math.round(legs.reduce((s, l) => s + l.min + (l.k === 'ride' ? l.wait + 1 : 0), 0));
    const railKm = rides.reduce((s, r) => s + r.stops.reduce((q, x, z) => q + (z ? km(r.stops[z - 1], x) : 0), 0), 0);
    return { min, legs, rides, railKm, changes: rides.length - 1, walk: legs.reduce((s, l) => s + (l.k === 'walk' ? l.min : 0), 0), sig: rides.map((r) => `${r.line}:${r.from.en}>${r.to.en}`).join('|') };
  }

  const cache = new Map();
  function cityFor(a, b) { for (const [c, net] of Object.entries(nets)) { const ok = (p) => net.st.some((s) => Math.abs(s.lat - p.lat) < 0.036 && Math.abs(s.lon - p.lon) < 0.04 && km(s, p) < 4); if (ok(a) && ok(b)) return c; } return null; }
  function options(a, b, mode = 'metro') {
    const key = `${mode}:${a.lat.toFixed(4)},${a.lon.toFixed(4)};${b.lat.toFixed(4)},${b.lon.toFixed(4)}`;
    if (cache.has(key)) return cache.get(key);
    const city = cityFor(a, b); let out = [];
    if (city) {
      const net = nets[city], only = ['tram', 'ferry'].includes(mode) ? [mode] : null;
      const best = (only && search(net, a, b, { only })) || search(net, a, b, {});
      if (best) {
        const alts = [search(net, a, b, { change: 14 }), search(net, a, b, { ww: 2.2 }), ...[...new Set(best.rides.map((r) => r.line))].slice(0, 3).map((n) => search(net, a, b, { ban: new Set([n]) }))].filter(Boolean);
        const seen = new Set([best.sig]); out = [best];
        for (const o of alts.sort((x, y) => x.min - y.min)) if (o && !seen.has(o.sig) && o.min <= best.min * 1.6 + 8 && o.walk <= best.walk + 25) { seen.add(o.sig); out.push(o); }
        if (!only) { const w = (o) => o.min + o.changes * CHANGE + o.walk * 0.4; out.sort((x, y) => w(x) - w(y)); }
        out = out.slice(0, 3); out.forEach((o) => { o.city = city; });
      }
    }
    cache.set(key, out); return out;
  }
  return { options, best: (a, b, m) => options(a, b, m)[0] || null, cityFor };
}

/* Hong Kong and Bucharest: timetable (buses, MTR, ferries) from Transitous. Returns the same shape as options(). */
export async function liveOptions(a, b, when, busOnly, tz = 'Asia/Hong_Kong', city = 'hk') {
  const q = new URLSearchParams({ fromPlace: `${a.lat},${a.lon}`, toPlace: `${b.lat},${b.lon}`, time: when.toISOString(), numItineraries: '4' }); if (busOnly) q.set('transitModes', 'BUS');
  const ctl = new AbortController(), tm = setTimeout(() => ctl.abort(), 9000);
  try {
    const r = await fetch(`https://api.transitous.org/api/v5/plan?${q}`, { signal: ctl.signal }); if (!r.ok) return null;
    const hm = (iso) => new Date(iso).toLocaleTimeString('en-GB', { hour: '2-digit', minute: '2-digit', timeZone: tz });
    const pt = (x) => ({ en: x.name, zh: '', lat: x.lat, lon: x.lon });
    const seen = new Map();
    for (const it of (await r.json()).itineraries || []) {
      const legs = []; const L = it.legs;
      L.forEach((l, i) => {
        if (l.mode === 'WALK') { const m = Math.round(l.duration / 60); if (m > 0) legs.push({ k: 'walk', min: m, km: (l.distance || 0) / 1000, to: i < L.length - 1 ? l.to.name : null, change: i > 0 && i < L.length - 1, a: i ? pt(l.from) : a, b: i < L.length - 1 ? pt(l.to) : b }); return; }
        const stops = [pt(l.from), ...(l.intermediateStops || []).map(pt), pt(l.to)];
        legs.push({ k: 'ride', line: l.routeShortName || l.displayName || l.mode, color: `#${l.routeColor || '455a64'}`, mode: l.mode === 'BUS' ? 'bus' : l.mode === 'FERRY' ? 'ferry' : l.mode === 'TRAM' ? 'tram' : 'metro', from: stops[0], to: stops[stops.length - 1], stops, n: stops.length - 1, min: Math.round(l.duration / 60), wait: 0, toward: { en: l.headsign || '' }, dep: hm(l.startTime), arr: hm(l.endTime), agency: l.agencyName });
      });
      const rides = legs.filter((l) => l.k === 'ride'); if (!rides.length) continue;
      const sig = rides.map((x) => x.line).join('|');
      if (seen.has(sig)) { if (seen.get(sig).also.length < 3) seen.get(sig).also.push(rides[0].dep); continue; }
      seen.set(sig, { live: 1, city, min: Math.round(it.duration / 60), legs, rides, changes: rides.length - 1, walk: legs.reduce((s, l) => s + (l.k === 'walk' ? l.min : 0), 0), sig, also: [] });
    }
    return [...seen.values()].sort((x, y) => x.min - y.min).slice(0, 3);
  } catch { return null; } finally { clearTimeout(tm); }
}
