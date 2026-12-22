const VERSION = 'tl-v5';
const SHELL = ['./', 'index.html', 'style.css', 'app.js', 'assistant.js', 'transit.js', 'data.enc', 'manifest.webmanifest', 'vendor/leaflet.js', 'vendor/leaflet.css', 'vendor/anthropic.mjs', 'fonts/schibsted.woff2', 'icons/icon-192.png', 'icons/icon-512.png'];
const TILE_HOSTS = /(\.is\.autonavi\.com|^tile\.openstreetmap\.org)$/;
const ROUTE_HOST = 'routing.openstreetmap.de';

self.addEventListener('install', (e) => { e.waitUntil(caches.open(VERSION).then((c) => c.addAll(SHELL)).then(() => self.skipWaiting())); });
self.addEventListener('activate', (e) => {
  e.waitUntil(caches.keys().then((keys) => Promise.all(keys.filter((k) => k.startsWith('tl-') && k !== VERSION).map((k) => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener('fetch', (e) => {
  const req = e.request; if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (TILE_HOSTS.test(url.hostname)) {
    e.respondWith(caches.open('tiles').then(async (c) => {
      const hit = await c.match(req.url); if (hit) return hit;
      const res = await fetch(req.url, { mode: 'cors' });
      if (res.ok) c.put(req.url, res.clone());
      return res;
    }).catch(() => new Response('', { status: 504 })));
    return;
  }
  if (url.hostname === ROUTE_HOST) {
    e.respondWith(fetch(req).then((res) => { const cl = res.clone(); caches.open('routes').then((c) => c.put(req, cl)); return res; }).catch(() => caches.match(req).then((r) => r || new Response('{"routes":[]}', { headers: { 'content-type': 'application/json' } }))));
    return;
  }
  if (url.origin === location.origin) {
    // network first with a short timeout, cache as the offline fallback
    e.respondWith(caches.open(VERSION).then(async (c) => {
      const net = fetch(req, { cache: 'no-cache' }).then((res) => { if (res.ok) c.put(req, res.clone()); return res; }).catch(() => null);
      const timeout = new Promise((r) => setTimeout(() => r(null), 3000));
      const res = await Promise.race([net, timeout]);
      if (res) return res;
      const hit = await c.match(req, { ignoreSearch: true });
      return hit || (await net) || new Response('Offline', { status: 503 });
    }));
  }
});
