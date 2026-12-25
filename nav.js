/* Route planner and live navigation. The app passes its helpers in X; the route maths at the top has no DOM. */
const RAD = Math.PI / 180;
const m2 = (a, b) => { const x = (b[1] - a[1]) * Math.cos((a[0] + b[0]) / 2 * RAD), y = b[0] - a[0]; return Math.hypot(x, y) * 111320; };   // metres, fine at city scale
const DIRS = { left: 'left', right: 'right', 'slight left': 'slightly left', 'slight right': 'slightly right', 'sharp left': 'sharp left', 'sharp right': 'sharp right', straight: 'straight', uturn: 'a U-turn' };
export function stepText(st) {
  const mv = st.maneuver || {}, on = st.name ? ` onto ${st.name}` : '', dir = DIRS[mv.modifier] || '';
  switch (mv.type) {
    case 'depart': return `Head out${st.name ? ` on ${st.name}` : ''}`;
    case 'arrive': return 'Arrive';
    case 'roundabout': case 'rotary': return `At the roundabout take exit ${mv.exit || 1}${on}`;
    case 'new name': case 'continue': return `Continue${dir && dir !== 'straight' ? ` ${dir}` : ''}${on}`;
    case 'fork': return `Keep ${dir || 'ahead'}${on}`;
    case 'merge': case 'on ramp': case 'off ramp': return `${mv.type === 'merge' ? 'Merge' : 'Take the ramp'}${dir ? ` ${dir}` : ''}${on}`;
    case 'end of road': return `At the end of the road turn ${dir || 'as signed'}${on}`;
    default: return !dir || dir === 'straight' ? `Go straight${on}` : dir === 'a U-turn' ? `Make a U-turn${on}` : `Turn ${dir}${on}`;
  }
}
// one OSRM route -> points, metres along the way for each point, and turns with their position along the way
export function shapeRoute(rt) {
  const g = rt.geometry.coordinates.map(([x, y]) => [y, x]), cum = [0]; for (let i = 1; i < g.length; i++) cum.push(cum[i - 1] + m2(g[i - 1], g[i]));
  const total = cum[cum.length - 1], scale = total / (rt.distance || total || 1); let run = 0;
  const steps = rt.legs.flatMap((l) => l.steps).map((s) => { const at = run * scale; run += s.distance; return { at, len: s.distance, text: stepText(s), type: s.maneuver?.type, mod: s.maneuver?.modifier || '', name: s.name || '' }; });
  const keep = steps.filter((s, i) => i === 0 || i === steps.length - 1 || !(s.type === 'new name' && /straight|^$/.test(s.mod)));
  return { g, cum, total, min: rt.duration / 60, steps: keep };
}
export const straight = (a, b) => { const g = [[a.lat, a.lon], [b.lat, b.lon]], d = m2(g[0], g[1]); return { g, cum: [0, d], total: d, min: d * 1.3 / 77, line: 1, steps: [{ at: 0, len: d, text: 'Head for the pin', type: 'depart', mod: '' }, { at: d, len: 0, text: 'Arrive', type: 'arrive', mod: '' }] }; };
// closest point of the route to the user, looking ahead of the last position first so loops do not jump
export function snap(rt, p, last = 0) {
  const look = (lo, hi) => {
    let best = { off: Infinity, at: 0, i: 0 };
    for (let i = 1; i < rt.g.length; i++) {
      if (rt.cum[i] < lo || rt.cum[i - 1] > hi) continue;
      const a = rt.g[i - 1], b = rt.g[i], kx = Math.cos(p.lat * RAD), dx = (b[1] - a[1]) * kx, dy = b[0] - a[0], q = dx * dx + dy * dy;
      const t = q ? Math.max(0, Math.min(1, (((p.lon - a[1]) * kx) * dx + (p.lat - a[0]) * dy) / q)) : 0, pt = [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t], off = m2([p.lat, p.lon], pt);
      if (off < best.off - 0.01) best = { off, at: rt.cum[i - 1] + (rt.cum[i] - rt.cum[i - 1]) * t, i, pt };
    }
    return best;
  };
  const near = look(last - 60, last + 400); return near.off < 40 ? near : look(-1, Infinity);
}
export const upcoming = (rt, at) => rt.steps.find((s, i) => i > 0 && s.at > at + 6) || rt.steps[rt.steps.length - 1];
export const pointAt = (rt, at) => { let i = 1; while (i < rt.g.length - 1 && rt.cum[i] < at) i++; const a = rt.g[i - 1], b = rt.g[i], f = Math.max(0, Math.min(1, (at - rt.cum[i - 1]) / ((rt.cum[i] - rt.cum[i - 1]) || 1))); return [a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f]; };

const memo = new Map();
export async function fetchRoutes(prof, a, b) {
  const base = prof === 'foot' ? 'https://routing.openstreetmap.de/routed-foot/route/v1/foot/' : 'https://routing.openstreetmap.de/routed-car/route/v1/driving/';
  const url = `${base}${a.lon.toFixed(5)},${a.lat.toFixed(5)};${b.lon.toFixed(5)},${b.lat.toFixed(5)}?overview=full&geometries=geojson&steps=true&alternatives=true`;
  if (memo.has(url)) return memo.get(url);
  for (let n = 0; n < 3; n++) {
    const ctl = new AbortController(), tm = setTimeout(() => ctl.abort(), 12000);
    try {
      const r = await fetch(url, { signal: ctl.signal });
      if (r.status === 429) { await new Promise((ok) => setTimeout(ok, 1500 * (n + 1))); continue; }
      const j = await r.json(); if (!j.routes?.length) return [];
      const out = j.routes.slice(0, 3).map(shapeRoute); memo.set(url, out); if (memo.size > 40) memo.delete(memo.keys().next().value); return out;
    } catch { return null; } finally { clearTimeout(tm); }
  }
  return null;
}

const metres = (m) => (m < 20 ? `${Math.max(5, Math.round(m / 5) * 5)} m` : m < 1000 ? `${Math.round(m / 10) * 10} m` : `${(m / 1000).toFixed(m < 10000 ? 1 : 0)} km`);
const spokenM = (m) => (m < 1000 ? `${Math.round(m / 10) * 10} metres` : `${(m / 1000).toFixed(1)} kilometres`);
function arrow(s) {
  const svg = (d, t = '') => `<svg class="turn" viewBox="0 0 24 24" aria-hidden="true"><g transform="${t}"><path d="${d}"/></g></svg>`;
  const up = 'M12 20V5M6 11l6-6 6 6', bend = 'M7 20v-7a4 4 0 0 1 4-4h8M14.5 4.5 19 9l-4.5 4.5';
  if (s.type === 'arrive') return svg('M12 21s-6.5-6-6.5-11a6.5 6.5 0 0 1 13 0c0 5-6.5 11-6.5 11ZM12 12.5a2.5 2.5 0 1 0 0-5 2.5 2.5 0 0 0 0 5Z');
  if (/roundabout|rotary/.test(s.type || '')) return svg('M12 21v-6M12 15a4.5 4.5 0 1 0-4.5-4.5M16 7l4-4M20 7V3h-4');
  switch (s.mod) {
    case 'right': return svg(bend); case 'left': return svg(bend, 'matrix(-1 0 0 1 24 0)');
    case 'slight right': return svg(up, 'rotate(40 12 12)'); case 'slight left': return svg(up, 'rotate(-40 12 12)');
    case 'sharp right': return svg(up, 'rotate(130 12 12)'); case 'sharp left': return svg(up, 'rotate(-130 12 12)');
    case 'uturn': return svg('M7 20V9a5 5 0 0 1 10 0v7M12.5 12l4.5 4.5 4.5-4.5');
    default: return svg(up);
  }
}
const use = (id) => `<svg><use href="#${id}"/></svg>`;

export function createNav(X) {
  const { $, $$, esc, fmtMin, fmtT, fmtKm, km } = X;
  let R = null;      // planner: {from, to, mode, uid, date, alts, ai, opts, oi}
  let N = null;      // navigation: {segs, si, to, uid, date, ...}
  let seq = 0;
  const L = window.L, group = () => X.layers.temp;
  const isMe = (f) => f === 'me';
  const pos = (f) => (isMe(f) ? X.me : f);
  const profOf = (m) => (m === 'walk' ? 'foot' : m === 'taxi' ? 'car' : null);
  const TRANSIT = ['metro', 'transit', 'tram', 'ferry', 'bus'];

  /* ---------- planner ---------- */
  function open(o) {
    let from = o.from || null;
    if (!from) {
      if (X.me && km(X.me, o.to) < 120) from = 'me'; else from = X.tripStart(o.to) || (X.me ? 'me' : null);
    }
    const k = from && pos(from) ? km(pos(from), o.to) : 9;
    R = { ...o, from, mode: o.mode || (k <= 1.4 ? 'walk' : from && X.transit(pos(from), o.to, 'metro').length ? 'metro' : 'taxi') };
    if (R.mode === 'transit') R.mode = 'metro';
    X.closeCard(); X.guard(); document.body.classList.add('routing'); $('#rt').classList.remove('tall'); X.showDay(false);
    if (R.start && isMe(R.from)) return load().then(() => { if (R?.start) begin(); });
    return load();
  }
  function close() { seq++; R = null; document.body.classList.remove('routing'); $('#rt').hidden = $('#rt-top').hidden = true; group().clearLayers(); X.showDay(true); }
  const pick = (which) => X.pickPlace(which === 'from' ? 'Choose a starting point' : 'Choose a destination', (p) => { if (!R) return; if (which === 'to' && p === 'me') return; if (which === 'from') R.from = p; else { R.to = p; R.uid = null; } R.alts = null; load(); });

  async function load() {
    const s = ++seq; R.alts = null; R.ai = 0; R.opts = []; R.oi = 0; R.busy = false; const a = R.from && pos(R.from), b = R.to;
    if (!a) { paint('<p class="rt-msg">Turn on location, or tap From and choose a starting point</p>'); return; }
    if (TRANSIT.includes(R.mode)) {
      const city = X.cityFor(a, b), live = X.liveCity(city);
      R.opts = R.mode === 'bus' ? [] : X.transit(a, b, R.mode); R.busy = live && R.mode !== 'ferry' && R.mode !== 'tram'; paint(); drawPlan(true);
      if (R.busy) {
        const got = await X.live(a, b, city, R.date, R.depart ?? X.nowMin(), R.mode === 'bus'); if (s !== seq || !R) return; R.busy = false;
        const best = R.opts[0]?.min; const more = (got || []).filter((o) => R.mode === 'bus' || (o.rides.some((r) => r.mode === 'bus') && (!best || o.min <= best * 1.5 + 8)));
        R.liveFail = got === null; R.opts = [...R.opts, ...more]; paint(); if (!best) drawPlan(true);
      }
      return;
    }
    const prof = profOf(R.mode); if (!prof) { paint(); drawPlan(true); return; }
    R.busy = true; paint(); drawPlan(true);
    const got = await fetchRoutes(prof, a, b); if (s !== seq || !R) return; R.busy = false; R.alts = got; paint(); drawPlan(true);
  }
  const carMin = (rt) => rt.min * 1.25;
  const mins = (rt) => (R.mode === 'taxi' ? carMin(rt) : rt.min);
  function paint(msg) {
    const a = R.from && pos(R.from), b = R.to, top = $('#rt-top'), el = $('#rt');
    top.hidden = el.hidden = false;
    top.innerHTML = `<button class="rt-x" id="rt-x" aria-label="Close directions">${use('i-down')}</button>
      <div class="rt-ends"><button id="rt-from"><i class="dot a"></i><span>${R.from ? esc(isMe(R.from) ? 'Your location' : R.from.n) : 'Choose a starting point'}</span></button><button id="rt-to"><i class="dot b"></i><span>${esc(b.n)}</span></button></div>
      <button class="rt-x" id="rt-swap" aria-label="Swap start and destination">${use('i-swap')}</button>`;
    $('#rt-x').onclick = close; $('#rt-from').onclick = () => pick('from'); $('#rt-to').onclick = () => pick('to');
    $('#rt-swap').onclick = () => { if (!R.from) return; const f = isMe(R.from) ? { n: 'Where you are now', lat: X.me.lat, lon: X.me.lon, c: R.to.c } : R.from; R.from = R.to.here ? 'me' : R.to; R.to = isMe(R.from) ? f : { ...f, here: f.n === 'Where you are now' }; R.uid = null; load(); };
    if (msg) { el.innerHTML = `<button class="grab" aria-label="Expand"></button>${msg}`; return; }
    const city = X.cityFor(a, b), own = ['train', 'ferry', 'tram'].filter((m) => m === R.mode || m === R.via);
    const tabs = ['walk', 'metro', ...(X.liveCity(city) ? ['bus'] : []), 'taxi', ...own].map((m) => {
      const e = X.estimateLeg(a, b, m, b.c); const rt = m === R.mode && R.alts?.[R.ai];
      const t = rt ? fmtMin(mins(rt)) : m === 'bus' ? '' : e.scheduled ? 'timetable' : m === 'metro' && !e.plan ? 'none' : fmtMin(e.min);
      return `<button class="rt-tab ${m === R.mode ? 'on' : ''}" data-m="${m}" aria-pressed="${m === R.mode}">${use(X.MODE[m].icon)}<span>${{ walk: 'Walk', metro: 'Metro', bus: 'Bus', taxi: b.c === 'gz' || b.c === 'sz' ? 'DiDi' : 'Car', train: 'Train', ferry: 'Ferry', tram: 'Tram' }[m]}</span><b>${t}</b></button>`;
    }).join('');
    const can = isMe(R.from) && X.me, app = X.appName(b); let body = '', ready = false;
    if (TRANSIT.includes(R.mode)) {
      ready = R.opts.length > 0;
      if (ready) body = R.opts.map((o, i) => X.transitHtml(o, i, o.live ? null : R.depart ?? X.nowMin(), R.date, i === R.oi)).join('') + `<p class="rt-note">${X.pay(R.opts[0].city)}</p>`;
      if (R.busy) body += `<p class="rt-msg">Looking up buses</p>`;
      else if (!ready && R.mode === 'ferry') body = '<p class="rt-msg">Follow the ferry time in your plan</p>';
      else if (!ready) body = `<p class="rt-msg">${R.mode === 'bus' ? (R.liveFail ? 'Bus times need a connection' : 'No direct bus for this time') : R.liveFail === false ? 'No metro, tram or bus connects these two places' : 'No metro or tram connects these two places. Take a car'}</p>`;
    } else if (profOf(R.mode)) {
      const rt = R.alts?.[R.ai];
      if (rt) {
        ready = true; const t = mins(rt);
        body = `<div class="rt-sum"><b>${fmtMin(t)}</b><span>${metres(rt.total)}, arrive ${fmtT((R.depart ?? X.nowMin()) + t)}</span></div>`
          + (R.alts.length > 1 ? `<div class="chips rt-alts">${R.alts.map((x, i) => `<button class="chip" data-a="${i}" aria-pressed="${i === R.ai}">${i ? 'Route ' + (i + 1) : 'Best'}, ${fmtMin(mins(x))}</button>`).join('')}</div>` : '')
          + `<details class="rt-steps"><summary>${rt.steps.length} steps</summary><ol>${rt.steps.map((x) => `<li>${arrow(x)}<span>${esc(x.text)}</span><small>${x.len > 4 ? metres(x.len) : ''}</small></li>`).join('')}</ol></details>`
          + (R.mode === 'taxi' ? '<p class="rt-note">Driving time is an estimate without live traffic</p>' : '');
      } else if (R.busy) body = '<p class="rt-msg">Finding the best way</p>';
      else { ready = !!can && km(a, b) < 40; body = `<p class="rt-msg">${R.alts ? 'No road connects these two places' : 'No connection. The line shows the direction, and guidance still works in a straight line'}</p>`; if (R.alts) ready = false; }
    } else body = '<p class="rt-msg">Follow the booked departure</p>';
    const scroll = el.querySelector('.rt-body')?.scrollTop || 0;
    el.innerHTML = `<button class="grab" aria-label="Expand or shrink"></button><div class="rt-tabs">${tabs}</div><div class="rt-body steps">${body}${b.approx ? `<p class="rt-note">This pin is approximate. ${app} finds the place by name</p>` : ''}<a class="rt-ext" href="${X.goUrl(b, R.mode)}" target="_blank" rel="noopener">Open in ${app} instead</a></div>
      <div class="rt-act">${can ? `<button class="btn ${R.mode === 'taxi' ? '' : 'accent'}" id="rt-go" ${ready ? '' : 'disabled'}>${R.mode === 'taxi' ? 'Follow on the map' : `${use('i-nav')}Start`}</button>` : X.me && km(X.me, b) < 120 ? `<button class="btn accent" id="rt-me">${use('i-locate')}From my location</button>` : ''}${R.mode === 'taxi' ? '<button class="btn accent" id="rt-drv">Taxi card</button>' : ''}</div>`;
    el.querySelector('.rt-body').scrollTop = scroll;
    el.querySelector('.grab').onclick = () => el.classList.toggle('tall');
    for (const x of $$('.rt-tab', el)) x.onclick = () => { R.mode = x.dataset.m; R.start = false; if (R.uid && !['train', 'ferry', 'flight'].includes(R.via)) X.saveMode(R.date, R.uid, R.mode); load(); };
    for (const x of $$('.rt-alts .chip', el)) x.onclick = () => { R.ai = +x.dataset.a; paint(); drawPlan(false); };
    $$('.tr-opt > summary', el).forEach((x, i) => { x.onclick = (e) => { e.preventDefault(); R.oi = i; paint(); drawPlan(true); }; });
    if ($('#rt-go')) $('#rt-go').onclick = begin; if ($('#rt-me')) $('#rt-me').onclick = () => { R.from = 'me'; load(); }; if ($('#rt-drv')) $('#rt-drv').onclick = () => X.openDriver(b);
  }
  const line = (g, o) => L.polyline(g.map(([a, b]) => X.disp(a, b)), { lineCap: 'round', lineJoin: 'round', ...o });
  function ends(a, b) {
    const mk = (p, c) => L.marker(X.disp(p.lat, p.lon), { icon: L.divIcon({ className: '', html: `<div class="rt-end ${c}"></div>`, iconSize: [18, 18], iconAnchor: [9, 9] }), interactive: false, zIndexOffset: 1500 });
    if (!isMe(R?.from)) group().addLayer(mk(a, 'a')); group().addLayer(mk(b, 'b'));
  }
  function drawPlan(fit) {
    const a = pos(R.from), b = R.to; group().clearLayers(); X.showMapFor((a.lat + b.lat) / 2, (a.lon + b.lon) / 2, b); let pts = [[a.lat, a.lon], [b.lat, b.lon]];
    if (R.opts.length) pts = X.transitLines(R.opts[R.oi], group()).concat(pts.map((p) => X.disp(...p)));
    else if (R.alts?.length) {
      R.alts.forEach((r, i) => { if (i === R.ai) return; const l = line(r.g, { color: '#8a929c', weight: 6, opacity: 0.75 }); l.on('click', () => { R.ai = i; paint(); drawPlan(false); }); group().addLayer(l); });
      const r = R.alts[R.ai]; group().addLayer(line(r.g, { color: '#fff', weight: 10, opacity: 0.95, interactive: false })); group().addLayer(line(r.g, { color: '#2a7be4', weight: 6, interactive: false }));
      pts = R.alts.flatMap((x) => x.g).concat(pts).map((p) => X.disp(...p));
    } else { group().addLayer(line(pts, { color: '#2a7be4', weight: 4, dashArray: '2 9', interactive: false })); pts = pts.map((p) => X.disp(...p)); }
    ends(a, b);
    if (fit) X.map.fitBounds(L.latLngBounds(pts), { paddingTopLeft: [32, $('#rt-top').offsetHeight + 28], paddingBottomRight: [32, (R.opts.length || R.busy ? innerHeight * 0.48 : Math.min($('#rt').offsetHeight, innerHeight * 0.5)) + 24], maxZoom: 17 });
  }

  /* ---------- navigation ---------- */
  const say = (t) => { if (!N?.voice || !('speechSynthesis' in window)) return; try { speechSynthesis.cancel(); const u = new SpeechSynthesisUtterance(t); u.lang = 'en-GB'; speechSynthesis.speak(u); } catch {} };
  const buzz = () => { try { navigator.vibrate?.(120); } catch {} };
  async function lock() { try { N && (N.wake = await navigator.wakeLock?.request('screen')); } catch {} }
  document.addEventListener('visibilitychange', () => { if (N && document.visibilityState === 'visible') lock(); });

  function begin() {
    if (!R || !X.me) return; const r = R, segs = [];
    if (r.opts.length) for (const l of r.opts[r.oi].legs) segs.push(l.k === 'ride' ? { t: 'ride', leg: l, min: l.min + (l.wait || 0) + 1 } : { t: 'walk', to: l.b, name: l.to || r.to.n, zh: l.zh, min: l.min, exitIn: l.exitIn, exitOut: l.exitOut, change: l.change });
    else { const rt = r.alts?.[r.ai] || straight(X.me, r.to); segs.push({ t: r.mode === 'taxi' ? 'car' : 'walk', to: r.to, name: r.to.n, rt, min: mins(rt), last: 1 }); }
    if (!segs.length) return; segs[segs.length - 1].last = 1;
    document.body.classList.remove('routing'); $('#rt').hidden = $('#rt-top').hidden = true; seq++; R = null;
    N = { segs, si: -1, to: r.to, uid: r.uid, date: r.date, follow: true, voice: X.LS.get('tm.voice', true), said: new Set(), off: 0, lastRe: 0 };
    document.body.classList.add('naving'); X.guard(); X.setFollow(false); lock(); go(0);
    N.timer = setInterval(X.sim() ? simStep : tick, X.sim() ? 400 : 1000);
  }
  async function go(i) {
    const n = N; n.si = i; n.at = 0; n.stop = 0; n.off = 0; const s = n.segs[i]; if (!s) return arrive();
    if (s.t === 'ride') { const l = s.leg; say(`${l.mode === 'ferry' ? 'Take the ferry' : `Take ${l.line}`}${l.toward?.en ? ` towards ${l.toward.en}` : ''}. Get off at ${l.to.en}, ${l.n} stop${l.n > 1 ? 's' : ''}.`); }
    else {
      if (!s.rt) { s.rt = straight(X.me, s.to); draw(); const got = await fetchRoutes('foot', X.me, s.to); if (N !== n || n.si !== i) return; if (got?.[0]) s.rt = got[0]; }
      n.said.clear(); const nx = upcoming(s.rt, 0); say(`${s.rt.steps[0].text}. ${nx.type === 'arrive' ? '' : `In ${spokenM(nx.at)}, ${nx.text}.`}`);
    }
    draw(); center(true); tick();
  }
  async function reroute() {
    const n = N, s = n.segs[n.si], now = Date.now(); if (n.re || now - n.lastRe < 9000) return; n.re = true; n.lastRe = now; paintNav();
    const got = await fetchRoutes(s.t === 'car' ? 'car' : 'foot', X.me, s.to); n.re = false; if (N !== n || n.segs[n.si] !== s) return;
    if (got?.[0]) { s.rt = got[0]; s.min = s.t === 'car' ? carMin(s.rt) : s.rt.min; n.at = 0; n.off = 0; n.said.clear(); say('New route.'); n.count = (n.count || 0) + 1; } draw(); tick();
  }
  function tick() {
    if (!N || N.done) return; const s = N.segs[N.si], me = X.me; if (!s || !me) return;
    if (s.t === 'ride') {
      const st = s.leg.stops; let bi = 0, bd = Infinity; st.forEach((x, i) => { const d = km(me, x); if (d < bd) { bd = d; bi = i; } });
      if (bd < 0.35 && bi > N.stop && (me.acc || 0) < 400) {
        N.stop = bi; if (bi === st.length - 2) { say(`Get off at the next stop, ${s.leg.to.en}.`); buzz(); }
        if (bi === st.length - 1) { say(`Get off here, ${s.leg.to.en}.`); buzz(); }
      }
      if (N.stop === st.length - 1 && km(me, s.leg.to) > 0.12 && N.segs[N.si + 1]?.t === 'walk') return go(N.si + 1);
    } else if (s.rt) {
      const q = snap(s.rt, me, N.at), car = s.t === 'car', lim = Math.max(car ? 55 : 35, Math.min(80, (me.acc || 0) * 1.3));
      if (me.t !== N.fix) { N.fix = me.t; N.off = q.off > lim ? N.off + 1 : 0; if (q.off <= lim || s.rt.line) N.at = q.at; }
      if (!s.rt.line && N.off >= 3) reroute();
      const rem = s.rt.total - N.at, direct = km(me, s.to) * 1000;
      if (direct < (car ? 40 : s.last ? 25 : 45) || (rem < 12 && direct < 90)) { return s.last ? arrive() : go(N.si + 1); }
      const nx = upcoming(s.rt, N.at), d = nx.at - N.at, key = Math.round(nx.at);
      if (nx.type !== 'arrive') {
        if (car && d < 420 && d > 120 && !N.said.has('f' + key)) { N.said.add('f' + key); say(`In ${spokenM(d)}, ${nx.text}.`); }
        if (d < (car ? 80 : 32) && !N.said.has('n' + key)) { N.said.add('n' + key); say(nx.text); buzz(); }
      }
      trail();
    }
    paintNav(); center();
  }
  function remaining() {
    let t = 0, d = 0; N.segs.forEach((s, i) => {
      if (i < N.si) return; const f = i > N.si ? 1 : s.t === 'ride' ? 1 - N.stop / s.leg.n : s.rt ? 1 - N.at / (s.rt.total || 1) : 1;
      t += s.min * Math.max(0, f); if (s.t !== 'ride') d += (s.rt ? s.rt.total : (s.min || 0) * 59) * Math.max(0, f);
    }); return { t: Math.max(1, Math.round(t)), d };
  }
  function paintNav() {
    const s = N.segs[N.si], top = $('#nv-top'), bot = $('#nv-bot'), { t, d } = remaining(); top.hidden = bot.hidden = false; let h;
    if (s.t === 'ride') {
      const l = s.leg, left = l.n - N.stop, nm = X.stName;
      h = `<div class="nv-ico">${X.pill(l)}</div><div class="nv-txt"><b>${N.stop ? (left === 0 ? 'Get off here' : left === 1 ? 'Get off at the next stop' : `${left} stops to go`) : `Take ${esc(l.line)}`}</b><span>${N.stop ? nm(l.to) : `${l.loop ? `direction of ${nm(l.next)}` : l.toward?.en ? `towards ${nm(l.toward)}` : ''}`}</span>${N.stop ? '' : `<small>${l.dep ? `Leaves ${l.dep}. ` : ''}Off at ${nm(l.to)}, ${l.n} stop${l.n > 1 ? 's' : ''}</small>`}</div>`;
    } else if (s.rt) {
      const nx = upcoming(s.rt, N.at), dist = Math.max(0, nx.at - N.at), i = s.rt.steps.indexOf(nx), th = s.rt.steps[i + 1];
      const goal = `${s.exitOut && N.at < 60 ? `Leave by exit ${esc(s.exitOut)}, to ` : ''}${s.last ? esc(N.to.n) : `${esc(s.name)}${s.exitIn ? `, entrance ${esc(s.exitIn)}` : ''}`}`;
      h = `<div class="nv-ico">${arrow(nx)}<em>${metres(dist)}</em></div><div class="nv-txt"><b>${N.re ? 'Finding a new route' : nx.type === 'arrive' ? (s.last ? 'Arrive' : `Enter ${esc(s.name)}`) : esc(nx.text)}</b><span>${s.rt.line ? 'Straight line, no connection' : nx.type !== 'arrive' && th && th.at - nx.at < 60 && th.type !== 'arrive' ? `then ${esc(th.text[0].toLowerCase() + th.text.slice(1))}` : `to ${goal}`}</span></div>`;
    } else h = '<div class="nv-txt"><b>Finding the way</b></div>';
    if (top.innerHTML !== h) top.innerHTML = h;
    const nextLbl = N.segs.length > 1 && !s.last ? (s.t === 'ride' ? 'I got off' : N.segs[N.si + 1]?.t === 'ride' ? 'I am at the stop' : 'Next step') : '';
    bot.innerHTML = `<div class="nv-eta"><b>${fmtMin(t)}</b><span>${d > 15 ? `${metres(d)}${N.segs.length > 1 ? ' on foot' : ''}, ` : ''}arrive ${fmtT(X.nowMin() + t)}</span></div>
      ${nextLbl ? `<button class="btn small" id="nv-next">${nextLbl}</button>` : ''}${N.follow ? '' : `<button class="btn small" id="nv-re">Re-centre</button>`}<button class="nv-b" id="nv-v" aria-pressed="${N.voice}" aria-label="Voice guidance">${use(N.voice ? 'i-voice' : 'i-mute')}</button><button class="btn small nv-end" id="nv-end">End</button>`;
    $('#nv-end').onclick = end; $('#nv-v').onclick = () => { N.voice = !N.voice; X.LS.set('tm.voice', N.voice); if (!N.voice) speechSynthesis?.cancel(); paintNav(); };
    if ($('#nv-re')) $('#nv-re').onclick = () => { N.follow = true; center(true); paintNav(); }; if ($('#nv-next')) $('#nv-next').onclick = () => go(N.si + 1);
  }
  let trailL = null, doneL = null;
  function draw() {
    group().clearLayers(); trailL = doneL = null; const s = N.segs[N.si]; if (!s) return;
    N.segs.forEach((x, i) => { if (i < N.si) return; if (x.t === 'ride') X.transitLines({ legs: [x.leg] }, group()); else if (i > N.si) group().addLayer(line(x.rt ? x.rt.g : [[N.segs[i - 1].leg?.to.lat ?? x.to.lat, N.segs[i - 1].leg?.to.lon ?? x.to.lon], [x.to.lat, x.to.lon]], { color: '#565e68', weight: 4, dashArray: '1 8', interactive: false })); });
    if (s.rt) { group().addLayer(line(s.rt.g, { color: '#fff', weight: 11, opacity: 0.95, interactive: false })); trailL = line(s.rt.g, { color: '#2a7be4', weight: 7, interactive: false, dashArray: s.rt.line ? '2 10' : null }); doneL = line([s.rt.g[0], s.rt.g[0]], { color: '#aeb6bf', weight: 7, interactive: false }); group().addLayer(trailL); group().addLayer(doneL); }
    group().addLayer(L.marker(X.disp(N.to.lat, N.to.lon), { icon: L.divIcon({ className: '', html: '<div class="rt-end b"></div>', iconSize: [18, 18], iconAnchor: [9, 9] }), interactive: false, zIndexOffset: 1500 }));
  }
  function trail() { if (!doneL) return; const rt = N.segs[N.si].rt, g = rt.g.filter((_, i) => rt.cum[i] < N.at); g.push(pointAt(rt, N.at)); if (g.length > 1) doneL.setLatLngs(g.map(([a, b]) => X.disp(a, b))); }
  // keep the user in the lower third, so more of the way ahead is visible
  function center(first) {
    if (!N?.follow || !X.me) return; X.showMapFor(X.me.lat, X.me.lon, X.me); const s = N.segs[N.si], z = first ? (s?.t === 'car' ? 16 : s?.t === 'ride' ? 14 : 18) : X.map.getZoom();
    const p = X.map.project(X.disp(X.me.lat, X.me.lon), z).subtract([0, innerHeight * 0.1]); X.map.setView(X.map.unproject(p, z), z, { animate: true, duration: 0.5 });
  }
  function arrive() {
    if (!N || N.done) return; N.done = true; clearInterval(N.timer); say(`You have arrived at ${N.to.n}.`); buzz();
    $('#nv-top').hidden = false; $('#nv-top').innerHTML = `<div class="nv-ico">${arrow({ type: 'arrive' })}</div><div class="nv-txt"><b>You have arrived</b><span>${esc(N.to.n)}</span></div>`;
    const uid = N.uid, date = N.date; $('#nv-bot').hidden = false; $('#nv-bot').innerHTML = `<div class="nv-eta"><b>${fmtT(X.nowMin())}</b><span>${esc(N.to.n)}</span></div>${N.to.zh ? '<button class="btn small" id="nv-card">Details</button>' : ''}<button class="btn small accent" id="nv-done">Done</button>`;
    $('#nv-done').onclick = () => { end(); if (uid) X.arrived(date, uid); }; if ($('#nv-card')) $('#nv-card').onclick = () => X.openDriver(N.to);
  }
  function end() {
    if (!N) return; clearInterval(N.timer); try { speechSynthesis?.cancel(); } catch {} N.wake?.release?.().catch(() => {}); N = null;
    document.body.classList.remove('naving'); $('#nv-top').hidden = $('#nv-bot').hidden = true; group().clearLayers(); X.afterNav();
  }
  // pretend mode: walk the route by itself, about ten times faster than real life
  function simStep() {
    if (!N || N.done) return; const s = N.segs[N.si]; if (!s) return;
    if (s.t === 'ride') { N.hold = (N.hold || 0) + 1; if (N.hold % 3) return; const st = s.leg.stops, i = Math.min(st.length - 1, N.stop + 1); if (N.stop === st.length - 1) { go(N.si + 1); return; } X.setMe(st[i].lat, st[i].lon, s.min / s.leg.n); }
    else if (s.rt) { const v = Math.max(s.t === 'car' ? 70 : 9, s.rt.total / 45), at = Math.min(s.rt.total, N.at + v), p = pointAt(s.rt, at); X.setMe(p[0], p[1], s.min * v / (s.rt.total || 1)); }
    tick();
  }
  return { open, close, end, tick, begin, get route() { return R; }, get nav() { return N; }, onDrag() { if (N && N.follow) { N.follow = false; paintNav(); } }, refresh() { if (R && isMe(R.from) && !R.alts && !R.opts.length && !R.busy) load(); } };
}
