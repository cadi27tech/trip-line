/* Trip assistant: Claude with live location, itinerary-editing tools and web search. Runs in the browser with the user's own key. */
const $ = (s, el = document) => el.querySelector(s);
const esc = (s) => String(s ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const LS = {
  get(k, d) { try { const v = localStorage.getItem(k); return v == null ? d : JSON.parse(v); } catch { return d; } },
  set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); return true; } catch { return false; } },
};
const DEFAULT_MODEL = 'claude-opus-5-5';
let Anthropic = null;
let busy = false;
let chat = LS.get('tm.chat', { msgs: [], view: [] });
let compat = LS.get('tm.ai.compat', { fallbacks: true, cache: true });

const SYSTEM_TPL = `You are the travel assistant inside Trip Line, a private map app for two travellers.

What you can do:
- Read the live situation with get_context (current time, their GPS position, today's plan with computed times) before answering anything about "now", "here", "next" or "nearby".
- Change their plan in the app with add_stop, update_stop, move_stop, remove_stop, optimize_day and create_place. Changes apply immediately and the user can undo them, so act when they ask for a change instead of asking for permission. Say briefly what you changed.
- Find real places with web_search and web_fetch, and coordinates with geocode. OpenStreetMap search is weak inside mainland China: when you add a mainland place you cannot pin exactly, create it with approx true and its Chinese name in zh, so the Go button opens Amap by name.
- Estimate travel with route. Show something on their map with show_on_map.

What you cannot do: book, pay, call or message anyone. Never say something is booked unless the plan already says so. Bookings and payments are the user's decision.

{{BRIEF}}

When you suggest a new place, check with web_search that it is open on that date and time, and give the price level. The user is on a phone on the street and waiting: use at most 3 web searches and 2 page reads per request unless asked to research deeply, never repeat a search, and when hours stay unconfirmed say so in one line instead of searching more. Times are local to each city. Answer in short plain sentences, sentence case, no headings unless needed, no em dashes or en dashes. Use the user's language.`;
const systemPrompt = () => SYSTEM_TPL.replace('{{BRIEF}}', A?.data?.brief || '');

const TOOLS = [
  { name: 'get_context', description: 'Current local time and date, the user GPS position with accuracy and nearest saved places, and the computed plan for today (or the selected day) with times, travel legs and late warnings. Call this first for anything about now, here, next or nearby.', input_schema: { type: 'object', properties: {}, additionalProperties: false } },
  { name: 'get_day', description: 'The plan for one day: each stop with uid, place id, name, computed start time, fixed flag, minutes spent, optional/skipped/done flags, the travel leg into it and lateness.', input_schema: { type: 'object', properties: { date: { type: 'string', description: 'YYYY-MM-DD' } }, required: ['date'], additionalProperties: false } },
  { name: 'search_places', description: 'Search the saved places of the trip (restaurants, bars, sights, hotels, stations) by text, city and category. Returns ids usable in add_stop.', input_schema: { type: 'object', properties: { query: { type: 'string' }, city: { type: 'string', enum: ['ist', 'gz', 'hk', 'sz', 'mo'] }, category: { type: 'string', enum: ['stay', 'move', 'eat', 'drink', 'see', 'relax'] }, near_me: { type: 'boolean', description: 'Sort by distance from the user' }, limit: { type: 'integer' } }, additionalProperties: false } },
  { name: 'geocode', description: 'Find coordinates for an address or place name with OpenStreetMap. Good in Istanbul, Hong Kong and Macau; weak for small businesses in mainland China.', input_schema: { type: 'object', properties: { query: { type: 'string' }, city: { type: 'string', enum: ['ist', 'gz', 'hk', 'sz', 'mo'] } }, required: ['query', 'city'], additionalProperties: false } },
  { name: 'create_place', description: 'Save a new place so it can be added to the plan. Returns its id.', input_schema: { type: 'object', properties: { name: { type: 'string' }, zh: { type: 'string', description: 'Chinese name and address for mainland, HK or Macau places' }, city: { type: 'string', enum: ['ist', 'gz', 'hk', 'sz', 'mo'] }, category: { type: 'string', enum: ['stay', 'move', 'eat', 'drink', 'see', 'relax'] }, lat: { type: 'number' }, lon: { type: 'number' }, note: { type: 'string', description: 'What to order or see, price level, hours' }, open: { type: 'string', description: 'Opening time HH:MM if known' }, approx: { type: 'boolean', description: 'True when the coordinates are only the area, not the exact door' } }, required: ['name', 'city', 'category', 'lat', 'lon'], additionalProperties: false } },
  { name: 'add_stop', description: 'Add a saved place to a day. Without position it is inserted where it adds the least travel.', input_schema: { type: 'object', properties: { date: { type: 'string' }, place_id: { type: 'string' }, position: { type: 'integer', description: '0-based index to insert before' }, time: { type: 'string', description: 'HH:MM' }, fixed: { type: 'boolean' }, duration_min: { type: 'integer' }, note: { type: 'string' }, optional: { type: 'boolean' } }, required: ['date', 'place_id'], additionalProperties: false } },
  { name: 'update_stop', description: 'Change a stop: time, fixed, minutes, note, optional, skipped or done. Optional and skipped stops are listed under "If there is time" and are not part of the timing. Set optional and skipped to false to put one in the plan.', input_schema: { type: 'object', properties: { date: { type: 'string' }, uid: { type: 'string' }, time: { type: 'string' }, fixed: { type: 'boolean' }, duration_min: { type: 'integer' }, note: { type: 'string' }, optional: { type: 'boolean' }, skipped: { type: 'boolean' }, done: { type: 'boolean' } }, required: ['date', 'uid'], additionalProperties: false } },
  { name: 'move_stop', description: 'Move a stop to another position in its day.', input_schema: { type: 'object', properties: { date: { type: 'string' }, uid: { type: 'string' }, to_index: { type: 'integer' } }, required: ['date', 'uid', 'to_index'], additionalProperties: false } },
  { name: 'remove_stop', description: 'Remove a stop from a day.', input_schema: { type: 'object', properties: { date: { type: 'string' }, uid: { type: 'string' } }, required: ['date', 'uid'], additionalProperties: false } },
  { name: 'optimize_day', description: 'Reorder the flexible stops of a day for the least travel and waiting, keeping fixed stops at their times. from_now on today keeps finished stops and plans the rest from the user position.', input_schema: { type: 'object', properties: { date: { type: 'string' }, from_now: { type: 'boolean' } }, required: ['date'], additionalProperties: false } },
  { name: 'route', description: 'Time and way between the user or a saved place and a saved place. transit returns the exact metro, tram or ferry lines, direction, stops, changes, exits and last train; use it whenever they ask how to get somewhere.', input_schema: { type: 'object', properties: { from: { type: 'string', description: 'place id or "me"' }, to: { type: 'string', description: 'place id' }, mode: { type: 'string', enum: ['walk', 'drive', 'transit'] } }, required: ['from', 'to', 'mode'], additionalProperties: false } },
  { name: 'show_on_map', description: 'Show a place or a whole day on the user map.', input_schema: { type: 'object', properties: { place_id: { type: 'string' }, date: { type: 'string' } }, additionalProperties: false } },
].map((t) => ({ ...t, eager_input_streaming: true }));
const SERVER_TOOLS = [
  { type: 'web_search_20260209', name: 'web_search', max_uses: 3 },
  { type: 'web_fetch_20260209', name: 'web_fetch', max_uses: 2 },
];

/* ---------- input validation (eager streaming means inputs are not server-validated) ---------- */
function validate(tool, input) {
  const s = TOOLS.find((t) => t.name === tool)?.input_schema; if (!s) return 'unknown tool';
  if (!input || typeof input !== 'object') return 'input is not an object';
  for (const r of s.required || []) if (input[r] == null) return `missing ${r}`;
  for (const [k, v] of Object.entries(input)) {
    const p = s.properties[k]; if (!p) return `unknown field ${k}`;
    if (p.type === 'string' && typeof v !== 'string') return `${k} must be a string`;
    if ((p.type === 'number' || p.type === 'integer') && typeof v !== 'number') return `${k} must be a number`;
    if (p.type === 'boolean' && typeof v !== 'boolean') return `${k} must be true or false`;
    if (p.enum && !p.enum.includes(v)) return `${k} must be one of ${p.enum.join(', ')}`;
  }
  if (input.time && !/^\d{2}:\d{2}$/.test(input.time)) return 'time must be HH:MM';
  return null;
}

/* ---------- tool execution ---------- */
function dayRows(A, date) {
  const { rows } = A.schedule(date, { fromNow: A.state.prefs.fromNow });
  return rows.map((r, i) => ({
    i, uid: r.it.uid, place_id: r.it.p, name: r.p.n, city: r.p.c, start: r.skipped || (r.past && !r.it.t) ? null : A.fmtT(r.start), planned_time: r.it.t || null,
    fixed: !!r.it.f, minutes: r.it.d || 0, optional: !!r.it.o, skipped: !!r.it.skip, done: !!r.it.done, note: r.it.x || undefined,
    leg_in: r.leg ? { mode: r.leg.mode, minutes: r.leg.min, km: +r.leg.km.toFixed(2), from_user: !!r.fromMe } : null,
    late_min: r.late > 0 ? Math.round(r.late) : undefined,
  }));
}
async function runTool(A, name, x, edits) {
  const S = A.state;
  const dayOk = (d) => { if (!S.days[d]) throw new Error(`no plan for ${d}; trip days are ${Object.keys(S.days).join(', ')}`); };
  switch (name) {
    case 'get_context': {
      const now = A.now(); const today = A.todayStr();
      const date = S.days[today] ? today : A.selDate;
      const me = A.me;
      const near = me ? Object.entries(A.allPlaces()).map(([id, p]) => ({ id, name: p.n, city: p.c, km: +A.km(me, p).toFixed(2) })).sort((a, b) => a.km - b.km).slice(0, 8) : [];
      const test = A.test && (A.test.kind === 'trip' ? 'The user is testing the app at home before the trip. Clock and location are simulated: answer as if they were real.' : 'The user is testing the app with a practice day in Bucharest, with real location and time. The booking on it is pretend.');
      return { ...(test ? { test_mode: test } : {}), local_time: now.toLocaleString('en-GB', { hour12: false }), utc_offset_min: -now.getTimezoneOffset(), today, trip_day: !!S.days[today], selected_day: A.selDate,
        location: me ? { lat: +me.lat.toFixed(5), lon: +me.lon.toFixed(5), accuracy_m: Math.round(me.acc || 0), age_s: Math.round((Date.now() - me.t) / 1000) } : 'unknown (no GPS fix yet)',
        nearest_saved_places: near, plan_date: date, plan_from_now: S.prefs.fromNow, plan: dayRows(A, date) };
    }
    case 'get_day': dayOk(x.date); return { date: x.date, title: A.data.days.find((d) => d.date === x.date)?.title, plan: dayRows(A, x.date) };
    case 'search_places': {
      const q = (x.query || '').toLowerCase();
      let list = Object.entries(A.allPlaces()).map(([id, p]) => ({ id, name: p.n, zh: p.zh, city: p.c, category: p.cat, note: p.note, tags: p.tags, approx: !!p.approx, km_from_me: A.me ? +A.km(A.me, p).toFixed(2) : undefined }));
      if (x.city) list = list.filter((p) => p.city === x.city);
      if (x.category) list = list.filter((p) => p.category === x.category);
      if (q) list = list.filter((p) => `${p.name} ${p.zh || ''} ${p.note || ''} ${(p.tags || []).join(' ')}`.toLowerCase().includes(q));
      if (x.near_me && A.me) list.sort((a, b) => a.km_from_me - b.km_from_me);
      return list.slice(0, x.limit || 15);
    }
    case 'geocode': {
      const box = { ist: '28.6,41.3,29.5,40.8', gz: '113.0,23.5,113.7,22.9', hk: '113.82,22.57,114.45,22.15', sz: '113.75,22.82,114.4,22.45', mo: '113.52,22.22,113.6,22.1' }[x.city];
      const r = await fetch(`https://nominatim.openstreetmap.org/search?${new URLSearchParams({ q: x.query, format: 'jsonv2', limit: '5', viewbox: box, bounded: '1' })}`);
      const j = await r.json();
      return j.map((h) => ({ lat: +(+h.lat).toFixed(6), lon: +(+h.lon).toFixed(6), name: h.display_name, type: h.type }));
    }
    case 'create_place': {
      const id = `c_${x.name.toLowerCase().replace(/[^a-z0-9]+/g, '_').slice(0, 24)}_${Math.random().toString(36).slice(2, 5)}`;
      S.places[id] = { n: x.name, zh: x.zh, c: x.city, cat: x.category, lat: x.lat, lon: x.lon, note: x.note, open: x.open, approx: x.approx ? 1 : undefined, custom: 1 };
      A.save(); edits.push(`Saved ${x.name}`); return { place_id: id };
    }
    case 'add_stop': {
      dayOk(x.date); if (!A.P(x.place_id)) throw new Error(`unknown place ${x.place_id}`);
      const p = A.P(x.place_id);
      const item = { p: x.place_id, uid: A.newUid(), d: x.duration_min ?? (p.cat === 'eat' ? 60 : p.cat === 'drink' ? 45 : 30), t: x.time, f: x.fixed ? 1 : 0, x: x.note, o: x.optional ? 1 : 0 };
      const at = x.position != null ? Math.max(0, Math.min(x.position, S.days[x.date].length)) : A.bestInsertIndex(x.date, item);
      S.days[x.date].splice(at, 0, item); A.save(); A.refresh(x.date);
      edits.push(`Added ${p.n} to ${A.dateLabel(x.date)}`); return { uid: item.uid, index: at, plan: dayRows(A, x.date) };
    }
    case 'update_stop': {
      dayOk(x.date); const it = S.days[x.date].find((i) => i.uid === x.uid); if (!it) throw new Error(`no stop ${x.uid} on ${x.date}`);
      if (x.time !== undefined) it.t = x.time; if (x.fixed !== undefined) it.f = x.fixed ? 1 : 0; if (x.duration_min !== undefined) it.d = x.duration_min;
      if (x.note !== undefined) it.x = x.note; if (x.optional !== undefined) it.o = x.optional ? 1 : 0; if (x.skipped !== undefined) it.skip = x.skipped; if (x.done !== undefined) it.done = x.done;
      A.save(); A.refresh(x.date); edits.push(`Updated ${A.P(it.p).n}`); return { plan: dayRows(A, x.date) };
    }
    case 'move_stop': {
      dayOk(x.date); const arr = S.days[x.date]; const i = arr.findIndex((s) => s.uid === x.uid); if (i < 0) throw new Error(`no stop ${x.uid}`);
      const [it] = arr.splice(i, 1); arr.splice(Math.max(0, Math.min(x.to_index, arr.length)), 0, it); A.save(); A.refresh(x.date);
      edits.push(`Moved ${A.P(it.p).n}`); return { plan: dayRows(A, x.date) };
    }
    case 'remove_stop': {
      dayOk(x.date); const arr = S.days[x.date]; const it = arr.find((s) => s.uid === x.uid); if (!it) throw new Error(`no stop ${x.uid}`);
      S.days[x.date] = arr.filter((s) => s !== it); A.save(); A.refresh(x.date); edits.push(`Removed ${A.P(it.p).n}`); return { plan: dayRows(A, x.date) };
    }
    case 'optimize_day': {
      dayOk(x.date); const r = A.optimizeDay(x.date, { fromNow: !!x.from_now }); A.refresh(x.date);
      if (r.changed) edits.push(`Reordered ${A.dateLabel(x.date)}`); return { changed: r.changed, minutes_saved: r.saved, plan: dayRows(A, x.date) };
    }
    case 'route': {
      const from = x.from === 'me' ? A.me : A.P(x.from); const to = A.P(x.to);
      if (!from) throw new Error(x.from === 'me' ? 'no GPS fix yet' : `unknown place ${x.from}`); if (!to) throw new Error(`unknown place ${x.to}`);
      if (x.mode === 'transit') { const o = A.transit(from, to, 'metro').slice(0, 2); return o.length ? o.map((p) => ({ minutes: p.min, changes: p.changes, steps: p.legs.map((l) => (l.k === 'walk' ? `walk ${l.min} min${l.to ? ` to ${l.to}` : ''}${l.exitOut ? `, leave by exit ${l.exitOut}` : ''}` : `${l.line} from ${l.from.en} towards ${l.toward?.en || l.next?.en}, ${l.n} stops, ${l.min} min, off at ${l.to.en}${l.last ? `, last train ${l.last}` : ''}`)) })) : { note: 'no metro, tram or ferry between these; suggest a taxi or bus' }; }
      const r = await A.fetchRoute(x.mode === 'walk' ? 'foot' : 'car', from, to);
      if (!r) return { straight_line_km: +A.km(from, to).toFixed(2), note: 'routing server unreachable' };
      return { minutes: Math.round(x.mode === 'walk' ? r.min : r.min * 1.25 + 6), km: +r.km.toFixed(2), note: x.mode === 'drive' ? 'taxi estimate incl. pickup and traffic margin' : undefined };
    }
    case 'show_on_map': {
      if (x.place_id) A.focusPlace(x.place_id); else if (x.date) A.focusDay(x.date);
      return { shown: true };
    }
  }
  throw new Error('unknown tool');
}

/* ---------- UI ---------- */
function md(s) {
  let h = esc(s);
  h = h.replace(/\*\*(.+?)\*\*/g, '<b>$1</b>').replace(/\[([^\]]+)\]\((https?:[^)\s]+)\)/g, '<a href="$2" target="_blank" rel="noopener">$1</a>');
  return h;
}
let root, A;
export function render(el, api, forceSetup) {
  root = el; A = api;
  if (A.noAsk && !forceSetup) {
    return renderHand();
  }
  const ai = LS.get('tm.ai', {});
  if (forceSetup) return renderSetup(ai);
  if (!ai.key || useHand) return renderHand();
  el.innerHTML = `<div class="ask-log" id="ask-log"></div>
    <div class="ask-bar"><textarea id="ask-in" rows="1" placeholder="Ask or tell me what to change"></textarea><button class="send" id="ask-send" aria-label="Send"><svg><use href="#i-send"/></svg></button></div>`;
  paint();
  const inp = $('#ask-in');
  inp.oninput = () => { inp.style.height = 'auto'; inp.style.height = `${Math.min(140, inp.scrollHeight)}px`; };
  inp.onkeydown = (e) => { if (e.key === 'Enter' && !e.shiftKey && matchMedia('(pointer:fine)').matches) { e.preventDefault(); send(); } };
  $('#ask-send').onclick = send;
}

/* ---------- Gemini, Qwen or DeepSeek: they get the question, their answer comes back as pins ---------- */
let useHand = false;
const hand = LS.get('tm.hand', { q: '', a: '' });
const keep = () => LS.set('tm.hand', hand);
const AIS = { gemini: ['Gemini', 'https://gemini.google.com/app'], qwen: ['Qwen', 'https://chat.qwen.ai/'], deepseek: ['DeepSeek', 'https://chat.deepseek.com/'] };
export function askAbout(p) {
  const q = `Tell me about ${p.n}${p.zh && p.zh !== p.n ? ` (${p.zh})` : ''}: is it open now, what should we order or see, about what price, and is there something better close by?`;
  if ($('#ask-in')) { const i = $('#ask-in'); i.value = q; i.oninput(); i.focus(); return; }
  hand.q = q; hand.a = ''; keep(); render(root, A);
}
// Only place names and times go in: no booking codes, names of people or notes.
function handPrompt(q) {
  const h = A.here, day = A.todayStr(), on = !!A.state.days[day], city = A.CITY[A.cityAt(h.lat, h.lon)].name;
  const near = Object.values(A.allPlaces()).map((p) => [A.km(h, p), p]).sort((a, b) => a[0] - b[0])[0];
  const left = on ? A.schedule(day, { fromNow: true }).rows.filter((r) => !r.past && !r.skipped && !r.it.done && r.end >= A.nowMin()).map((r) => `${A.fmtT(r.start)} ${r.p.n}`) : [];
  return `${q}

About us: two travellers on foot and by public transport. We like good value, local food, craft beer, old and spooky places, quiet views.
Now: ${A.now().toLocaleString('en-GB', { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric', hour: '2-digit', minute: '2-digit' })}, ${city}.
${h.gps ? `We are at ${h.lat.toFixed(4)}, ${h.lon.toFixed(4)}${near && near[0] < 1.5 ? `, close to ${near[1].n}${near[1].zh ? ` ${near[1].zh}` : ''}` : ''}.` : `We are in ${city}.`}
${left.length ? `Still on today's plan: ${left.join(', ')}.\n` : ''}
Search the web if you can, and say so when you are not sure a place is open. Keep it short. Suggest real places near us only.
Then list every place you suggest, one per line, exactly like this, so my map can read it:
PLACE | name in English | name in local writing | street or area | why, in a few words`;
}
export function readPlaces(text) {
  const out = [];
  for (const raw of String(text).split(/\r?\n/)) {
    const m = raw.replace(/\\\|/g, '|').replace(/[*`_]/g, '').replace(/[｜丨│┃]|\t+/g, '|').replace(/\[([^\]]+)\]\([^)]*\)/g, '$1').replace(/\[\d+\]|【[^】]*】/g, '').match(/\bPLACE\s*\d*\s*[|:：]\s*(?:\d+[.)]\s*)?(.+)/i); if (!m) continue;
    const [en, zh, area, why] = m[1].split('|').map((x) => x.trim());
    if (!en || /^name in english$/i.test(en) || out.some((o) => o.en === en)) continue;
    out.push({ en, zh: zh && zh !== en && !/^(-|n\/?a|none)$/i.test(zh) ? zh : '', area: area || '', why: why || '' });
  }
  return out.slice(0, 12);
}
function copyText(t) {
  if (navigator.clipboard?.writeText) return navigator.clipboard.writeText(t).then(() => true, () => false);
  const x = document.createElement('textarea'); x.value = t; document.body.appendChild(x); x.select(); let ok = false; try { ok = document.execCommand('copy'); } catch { /* shown below */ } x.remove(); return Promise.resolve(ok);
}
function renderHand() {
  const cn = A.mainland(A.here), order = cn ? ['qwen', 'deepseek', 'gemini'] : ['gemini', 'qwen', 'deepseek'], ai = LS.get('tm.ai', {});
  root.innerHTML = `<div class="hand">
    <label for="h-q">Your question</label>
    <textarea id="h-q" rows="3" placeholder="Good craft beer near us, open now?">${esc(hand.q)}</textarea>
    <div class="sugg">${['Good local food near us, open now', 'A quiet bar with a view near us', 'We have 2 free hours, what is worth it near here?'].map((s) => `<button class="chip">${s}</button>`).join('')}</div>
    <div class="actions">${order.map((k, i) => `<a class="btn ${i ? '' : 'accent'}" data-ai="${k}" href="${AIS[k][1]}" target="_blank" rel="noopener">${i ? AIS[k][0] : `Copy and open ${AIS[k][0]}`}</a>`).join('')}</div>
    <p>Each button copies your question with the time, your location and today's places, then opens that AI. Paste it there. Booking codes are never included.</p>
    <label for="h-a">Its answer</label>
    <textarea id="h-a" rows="4" placeholder="Paste the whole answer here">${esc(hand.a)}</textarea>
    <div class="actions"><button class="btn" id="h-paste">Paste</button><button class="btn accent" id="h-find">Show places on the map</button></div>
    <p id="h-out" role="status"></p>
    ${A.noAsk ? `<p>Claude is not offered in ${esc(A.noAsk)}. It works again in Istanbul and at home.</p>` : `<button class="btn small ghost" id="h-claude">${ai.key ? 'Back to Claude' : 'Set up Claude, which can also change the plan'}</button>`}</div>`;
  const q = $('#h-q'), a = $('#h-a');
  q.oninput = () => { hand.q = q.value; keep(); }; a.oninput = () => { hand.a = a.value; keep(); };
  for (const b of root.querySelectorAll('.sugg .chip')) b.onclick = () => { q.value = b.textContent; q.oninput(); };
  for (const l of root.querySelectorAll('[data-ai]')) l.onclick = (e) => {
    if (!q.value.trim()) { e.preventDefault(); q.focus(); A.toast('Write a question first'); return; }
    copyText(handPrompt(q.value.trim())).then((ok) => A.toast(ok ? `Copied. Paste it in ${AIS[l.dataset.ai][0]}` : 'Could not copy. Type the question there'));
  };
  $('#h-paste').onclick = async () => { try { const t = await navigator.clipboard.readText(); if (!t.trim()) throw 0; a.value = t; a.oninput(); findAll(); } catch { a.focus(); A.toast('Hold the box and choose Paste'); } };
  $('#h-find').onclick = findAll;
  if ($('#h-claude')) $('#h-claude').onclick = () => { useHand = false; render(root, A, !ai.key); };
}
let findSeq = 0;
async function findAll() {
  const out = $('#h-out'), list = readPlaces(hand.a), seq = ++findSeq;
  if (!list.length) { out.textContent = hand.a.trim() ? '' : 'Paste the answer first.'; if (hand.a.trim()) { $('#toast').classList.remove('show'); out.innerHTML = 'I found no places in this answer.<br><button class="btn small" id="h-again">Copy a follow-up question</button>'; $('#h-again').onclick = () => copyText('Now list every place you suggested, one per line, exactly like this and nothing else:\nPLACE | name in English | name in local writing | street or area | why, in a few words').then((ok) => A.toast(ok ? 'Copied. Paste it in the same chat' : 'Could not copy')); } return; }
  const c = A.here, cn = A.mainland(c), city = A.CITY[A.cityAt(c.lat, c.lon)], ids = [];
  for (const [i, x] of list.entries()) { out.textContent = `Looking on the map, ${i + 1} of ${list.length}`; ids.push(await A.findPlace(x.en, x.zh, c)); if (seq !== findSeq || !out.isConnected) return; }
  out.textContent = '';
  const sub = (x) => [x.why, x.area].filter(Boolean).join('. ');
  const found = list.map((x, i) => [ids[i], sub(x)]).filter(([id], i, all) => id && all.findIndex((y) => y[0] === id) === i), miss = list.filter((x, i) => !ids[i]);
  const link = (x) => (cn ? `https://uri.amap.com/search?keyword=${encodeURIComponent(x.zh || x.en)}&city=${encodeURIComponent(city.amap)}&src=tripline&callnative=1` : `https://www.google.com/maps/search/?api=1&query=${encodeURIComponent([x.en, x.zh, x.area, city.name].filter(Boolean).join(' '))}`);
  A.results(found.map((x) => x[0]), `<h3>From the AI answer</h3><div class="sub">AI can name places that closed or never existed. Check before going far.</div>
    <div class="near-list">${found.map(([id, s]) => A.row(id, s)).join('')}</div>
    ${miss.length ? `<div class="section-h">${ids.includes(null) ? 'Map search did not answer for these' : 'Not found on this map'}</div>${miss.map((x) => `<a class="prow" href="${esc(link(x))}" target="_blank" rel="noopener"><i style="--c:var(--text-3)"></i><span><div class="n">${esc(x.en)} <span class="zh">${esc(x.zh)}</span></div><div class="s">${esc(sub(x))}</div></span><span class="d">Open in ${cn ? 'Amap' : 'Google Maps'}</span></a>`).join('')}` : ''}`);
}

function renderSetup(ai) {
  root.innerHTML = `<div class="setup"><p>The assistant uses your own Anthropic API key. It is stored only on this phone and sent only to the API address below.</p>
    <input id="ai-key" type="password" placeholder="sk-ant-..." value="${esc(ai.key || '')}" autocomplete="off">
    <input id="ai-base" type="url" placeholder="API address" value="${esc(ai.base || 'https://api.anthropic.com')}">
    <input id="ai-model" type="text" placeholder="Model" value="${esc(ai.model || DEFAULT_MODEL)}">
    <p>Ask works in Romania and Turkey. Claude is not offered in mainland China, Hong Kong or Macau, so there Ask hands your question to Gemini or Qwen instead.</p>
    <button class="btn primary" id="ai-save">Save</button>
    <button class="btn ghost" id="ai-new">Start a new conversation</button></div>`;
  $('#ai-save').onclick = () => { LS.set('tm.ai', { key: $('#ai-key').value.trim(), base: $('#ai-base').value.trim() || 'https://api.anthropic.com', model: $('#ai-model').value.trim() || DEFAULT_MODEL }); render(root, A); };
  $('#ai-new').onclick = () => { chat = { msgs: [], view: [] }; LS.set('tm.chat', chat); render(root, A); };
}
function paint(streaming) {
  const log = $('#ask-log'); if (!log) return;
  if (!chat.view.length && !streaming) {
    log.innerHTML = `<div class="ask-empty"><div>Ask about where you are, what is next, or tell me what to change. I can see your location and your plan, search the web and edit the plan.</div>
      <div class="sugg">${['What is next and how do we get there?', 'We are tired, simplify the rest of today', 'Find a good craft beer bar near us that is open now', 'Move tomorrow lunch one hour later'].map((s) => `<button class="chip">${s}</button>`).join('')}</div>
      <div class="sugg"><button class="btn small ghost" id="ai-other">Use Gemini or Qwen</button><button class="btn small ghost" id="ai-settings">Assistant settings</button></div></div>`;
    for (const b of log.querySelectorAll('.sugg .chip')) b.onclick = () => { $('#ask-in').value = b.textContent; send(); };
    $('#ai-settings').onclick = () => render(root, A, true);
    $('#ai-other').onclick = () => { useHand = true; render(root, A); };
    return;
  }
  log.innerHTML = chat.view.map((v, i) => {
    if (v.role === 'user') return `<div class="msg user">${esc(v.text)}</div>`;
    if (v.role === 'act') return `<div class="act ${v.edit ? 'edit' : ''}"><svg><use href="#${v.edit ? 'i-check' : 'i-sparkle'}"/></svg>${esc(v.text)}${v.undo != null ? ` <button class="btn small ghost" data-undo="${i}">Undo</button>` : ''}</div>`;
    return `<div class="msg bot">${md(v.text)}</div>`;
  }).join('') + (streaming ? `<div class="msg bot" id="live">${md(streaming === true ? '' : streaming)}</div>` : '') + (busy && !streaming ? '<div class="typing">Thinking</div>' : '') +
    (!busy ? '<button class="btn small ghost" id="ai-clear" style="justify-self:start">New conversation</button>' : '');
  for (const b of log.querySelectorAll('[data-undo]')) b.onclick = () => undo(+b.dataset.undo);
  $('#ai-clear') && ($('#ai-clear').onclick = () => { chat = { msgs: [], view: [] }; LS.set('tm.chat', chat); paint(); });
  const body = $('#sheet-body'); body.scrollTop = body.scrollHeight;
}
function persist() {
  // keep the stored history bounded; cut only at a plain user text turn so tool pairs stay intact
  let msgs = chat.msgs;
  while (JSON.stringify(msgs).length > 600000) {
    const cut = msgs.findIndex((m, i) => i > 0 && m.role === 'user' && typeof m.content === 'string');
    if (cut <= 0) { msgs = []; break; } msgs = msgs.slice(cut);
  }
  chat.msgs = msgs; chat.view = chat.view.slice(-120);
  LS.set('tm.chat', chat);
}
function changed(snapshot) {
  const old = JSON.parse(snapshot), S = A.state;
  return { days: Object.keys(S.days).filter((d) => JSON.stringify(S.days[d]) !== JSON.stringify(old.days[d])), places: Object.keys(S.places).filter((k) => !old.places[k]) };
}
function undo(i) {
  const v = chat.view[i]; if (!v?.snapshot) return;
  if (!!v.test !== !!A.test) { A.toast(v.test ? 'That change was made in a test' : 'End the test first'); return; }
  const old = JSON.parse(v.snapshot); A.putBack(old, v.days || Object.keys(old.days), v.places); v.undo = null; v.text += ' (undone)'; delete v.snapshot;
  chat.msgs.push({ role: 'user', content: 'I pressed Undo: the plan edits from your previous reply were reverted.' });
  chat.msgs.push({ role: 'assistant', content: 'Understood, the previous edits are reverted.' });
  persist(); A.refresh(A.selDate); paint();
}

async function client() {
  if (!Anthropic) Anthropic = (await import('./vendor/anthropic.mjs')).default;
  const ai = LS.get('tm.ai', {});
  return { c: new Anthropic({ apiKey: ai.key, baseURL: ai.base || undefined, dangerouslyAllowBrowser: true, maxRetries: 2, timeout: 180000 }), model: ai.model || DEFAULT_MODEL };
}
function params(model) {
  const p = { model, max_tokens: 16000, thinking: { type: 'adaptive' }, system: systemPrompt(), tools: [...TOOLS, ...SERVER_TOOLS], messages: chat.msgs };
  p.betas = [];
  // the saved chat outlives app updates and trimming: old reasoning that no longer matches is dropped, not refused with a 400
  if (compat.bind !== false) { p.betas.push('thinking-binding-controls-2026-08-01'); p.thinking.block_binding = { prefix_mismatch_behavior: 'drop_block' }; }
  if (compat.fallbacks) { p.betas.push('server-side-fallback-2026-07-01'); p.fallbacks = 'default'; }
  if (compat.cache) p.cache_control = { type: 'ephemeral' };
  return p;
}

// what was said, without tool calls and reasoning: always a valid history
function plainHistory(msgs) {
  const out = [];
  for (const m of msgs) {
    const t = typeof m.content === 'string' ? m.content : m.content.filter((b) => b.type === 'text').map((b) => b.text).join('').trim(); if (!t) continue;
    if (out.at(-1)?.role === m.role) out.at(-1).content += `\n\n${t}`; else out.push({ role: m.role, content: t });
  }
  while (out[0]?.role === 'assistant') out.shift();
  return out;
}
const NO_CREDIT = /credit balance|billing|spend limit|usage limit/i;
async function send() {
  if (busy) return;
  if (A.noAsk) return render(root, A);
  const inp = $('#ask-in'); const text = inp.value.trim(); if (!text) return;
  inp.value = ''; inp.style.height = 'auto';
  busy = true;
  const snapshot = JSON.stringify(A.state);
  chat.msgs.push({ role: 'user', content: text });
  chat.view.push({ role: 'user', text });
  paint();
  const edits = [];
  try {
    const { c, model } = await client();
    let drops = 0, healed = false;
    for (let turn = 0; turn < 12; turn++) {
      let live = '';
      let msg;
      try {
        const stream = c.beta.messages.stream(params(model));
        stream.on('text', (d) => { live += d; const el = $('#live'); if (el) el.innerHTML = md(live); else paint(live); });
        msg = await stream.finalMessage();
      } catch (err) {
        const m = String(err?.message || err);
        if (err?.status === 400 && compat.bind !== false && /block_binding|binding-controls/i.test(m) && !/signature/i.test(m)) { compat.bind = false; LS.set('tm.ai.compat', compat); turn--; continue; }
        if (err?.status === 400 && compat.fallbacks && /fallback/i.test(m)) { compat.fallbacks = false; LS.set('tm.ai.compat', compat); turn--; continue; }
        if (err?.status === 400 && compat.cache && /cache_control/i.test(m)) { compat.cache = false; LS.set('tm.ai.compat', compat); turn--; continue; }
        // a saved chat the service will not take back: go on with the words only, once
        if (err?.status === 400 && !healed && !NO_CREDIT.test(m) && chat.msgs.length > 1 && typeof chat.msgs.at(-1).content === 'string') { healed = true; chat.msgs = plainHistory(chat.msgs); turn--; continue; }
        // mobile data drops mid-stream: nothing was saved from this turn, so retry it a few times
        if ((!err?.status || err.status >= 500 || err.status === 529) && drops < 3 && navigator.onLine !== false) { drops++; paint(); await new Promise((r) => setTimeout(r, 1500 * drops)); turn--; continue; }
        throw err;
      }
      const textOut = msg.content.filter((b) => b.type === 'text').map((b) => b.text).join('');
      if (msg.stop_reason === 'refusal') { chat.view.push({ role: 'bot', text: textOut || 'The model declined this request. Try rephrasing it.' }); break; }
      chat.msgs.push({ role: 'assistant', content: msg.content });
      for (const b of msg.content) if (b.type === 'server_tool_use') chat.view.push({ role: 'act', text: b.name === 'web_search' ? `Searched the web: ${b.input?.query || ''}` : `Read ${b.input?.url || 'a page'}` });
      if (textOut.trim()) chat.view.push({ role: 'bot', text: textOut.trim() });
      if (msg.stop_reason === 'pause_turn') { paint(); continue; }
      const uses = msg.content.filter((b) => b.type === 'tool_use');
      if (msg.stop_reason === 'max_tokens' && uses.length) chat.msgs.push({ role: 'user', content: uses.map((u) => ({ type: 'tool_result', tool_use_id: u.id, is_error: true, content: 'Not run: the answer was cut off' })) });
      if (msg.stop_reason === 'max_tokens') { chat.view.push({ role: 'act', text: 'The answer was cut off. Ask me to continue.' }); break; }
      if (!uses.length) break;
      const results = [];
      for (const u of uses) {
        const bad = validate(u.name, u.input);
        if (bad) { results.push({ type: 'tool_result', tool_use_id: u.id, is_error: true, content: `Invalid input: ${bad}` }); continue; }
        try {
          const out = await runTool(A, u.name, u.input, edits);
          results.push({ type: 'tool_result', tool_use_id: u.id, content: JSON.stringify(out) });
          if (u.name === 'get_context') chat.view.push({ role: 'act', text: 'Checked your location and plan' });
        } catch (e) {
          results.push({ type: 'tool_result', tool_use_id: u.id, is_error: true, content: String(e.message || e) });
        }
      }
      chat.msgs.push({ role: 'user', content: results });
      paint(true);
    }
  } catch (err) {
    const st = err?.status; const m = String(err?.message || err);
    let hint = '';
    if (NO_CREDIT.test(m)) hint = ' The Anthropic account has no credit left or hit its limit. Check Billing at platform.claude.com. Gemini or Qwen still work from this tab.';
    else if (st === 401) hint = ' Check the API key in assistant settings.';
    else if (st === 403) hint = ' Claude is not available from here. The map and plan still work.';
    else if (st === 429) hint = ' Rate limit, wait a minute.';
    else if (!navigator.onLine || /fetch|network/i.test(m)) hint = ' No connection right now. The map and plan still work offline.';
    else if (st === 404) hint = ' This model name is not known. Check it in assistant settings.';
    else if (st) hint = ` ${String(err?.error?.error?.message || m).slice(0, 180)}`;
    chat.view.push({ role: 'act', text: `Request failed${st ? ` (${st})` : ''}.${hint}` });
    // drop a dangling user turn so the history stays valid
    const last = chat.msgs[chat.msgs.length - 1];
    if (last?.role === 'user' && typeof last.content === 'string') chat.msgs.pop();
  }
  if (edits.length) chat.view.push({ role: 'act', edit: true, text: edits.join('. '), undo: 1, snapshot, ...changed(snapshot), test: !!A.test });
  busy = false; persist(); paint();
}
