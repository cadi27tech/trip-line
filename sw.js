const VERSION = 'tl-v14';
const SHELL = ['./', 'index.html', 'style.css', 'app.js', 'assistant.js', 'transit.js', 'nav.js', 'data.enc', 'manifest.webmanifest', 'vendor/leaflet.js', 'vendor/leaflet.css', 'vendor/anthropic.mjs', 'fonts/schibsted.woff2', 'icons/icon-192.png', 'icons/icon-512.png'];
const TILE_HOSTS = /(\.is\.autonavi\.com|^tile\.openstreetmap\.org)$/;
const ROUTE_HOST = 'routing.openstreetmap.de';

self.addEventListener('install', (e) => { e.waitUntil(caches.open(VERSION).then((c) => c.addAll(SHELL.map((u) => new Request(u, { cache: 'reload' })))).then(() => self.skipWaiting())); });
self.addEventListener('activate', (e) => {
  e.waitUntil(caches.keys().then((keys) => Promise.all(keys.filter((k) => k.startsWith('tl-') && k !== VERSION).map((k) => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener('fetch', (e) => {
  const req = e.request; if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (TILE_HOSTS.test(url.hostname)) {
    e.respondWith(caches.open('tiles').then(async (c) => {
      const hit = await c.match(req.url); if (hit) return hit;
      const res = await fetch(req.url, { mode: 'cors', signal: AbortSignal.timeout(12000) }); // a tile that never answers would also hold back an app update
      if (res.ok) c.put(req.url, res.clone());
      return res;
    }).catch(() => new Response('', { status: 504 })));
    return;
  }
  if (url.hostname === ROUTE_HOST) {
    // roads do not change during the trip: a saved route is instant and works on a dead link
    e.respondWith(caches.open('routes').then(async (c) => { const hit = await c.match(req.url); if (hit) return hit; const res = await fetch(req); if (res.ok) c.put(req.url, res.clone()); return res; }).catch(() => Response.error()));
    return;
  }
  if (url.origin === location.origin) {
    // saved copy first: opens at once on a slow or blocked link, and one version never mixes with another.
    // Every release bumps VERSION, so a new sw.js brings the whole new set.
    e.respondWith(caches.open(VERSION).then(async (c) => {
      const hit = await c.match(req, { ignoreSearch: true }); if (hit) return hit;
      const res = await fetch(req); if (res.ok) c.put(req, res.clone());
      return res;
    }).catch(() => new Response('Offline', { status: 503 })));
  }
});
