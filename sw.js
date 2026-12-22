// Service worker de "Marcas en plano": permite abrir y usar la app sin cobertura.
// Al publicar una versión nueva de la app, sube el número de CACHE para que los móviles la descarguen.
const CACHE = 'marcas-plano-v55';
const PDFJS = 'https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/';
const LOCAL = ['./', './index.html', './planificacion.js?v=55', './manifest.webmanifest', './icons/icon-192.png', './icons/icon-512.png',
  './icons/icon-maskable-512.png', './icons/apple-touch-icon.png'];
const CDN = [PDFJS + 'pdf.min.js', PDFJS + 'pdf.worker.min.js', 'https://cdn.jsdelivr.net/npm/pdf-lib@1.17.1/dist/pdf-lib.min.js'];
// Rutas propias que sirven el visor de PDF guardado (el "worker" tiene que ser del mismo origen que la app)
// Lector de etiquetas (OCR): se descarga y se guarda la primera vez que se usa con conexión
const TESS = 'https://cdn.jsdelivr.net/npm/tesseract.js@5.1.1/dist/';
const VENDOR = { 'vendor/pdf.min.js': CDN[0], 'vendor/pdf.worker.min.js': CDN[1], 'vendor/tesseract.worker.min.js': TESS + 'worker.min.js' };

self.addEventListener('install', e => {
  e.waitUntil((async () => {
    const c = await caches.open(CACHE);
    // 'reload': directo del servidor, sin pasar por la caché del navegador (podría colar un index.html viejo)
    await c.addAll(LOCAL.map(u => new Request(u, { cache: 'reload' })));
    // el visor de PDF se guarda si hay conexión; si falla, se guardará la próxima vez que se use
    await Promise.all(CDN.map(u => c.add(u).catch(() => {})));
    self.skipWaiting();
  })());
});

self.addEventListener('activate', e => {
  e.waitUntil((async () => {
    // lo ya descargado (lector OCR, librerías de PDF) pasa a la versión nueva: sigue funcionando sin cobertura
    const now = await caches.open(CACHE);
    for (const k of await caches.keys()) if (k !== CACHE && k.startsWith('marcas-plano-')) {
      try { const old = await caches.open(k);
        for (const r of await old.keys()) if (!r.url.startsWith(self.location.origin) && !await now.match(r)) await now.put(r, await old.match(r)); } catch (_) {}
      await caches.delete(k);
    }
    await self.clients.claim();
  })());
});

async function fromCacheOrNet(req) {
  const c = await caches.open(CACHE);
  const hit = await c.match(req);
  if (hit) return hit;
  const res = await fetch(req);
  if (res.ok || res.type === 'opaque') c.put(req, res.clone());
  return res;
}

// Red primero (para recibir versiones nuevas), con límite de espera; si no hay red, lo guardado
async function netFirst(req, key) {
  const c = await caches.open(CACHE);
  try {
    const res = await Promise.race([fetch(req), new Promise((_, rej) => setTimeout(() => rej(new Error('lento')), 4000))]);
    if (res.ok) c.put(key || req, res.clone());
    return res;
  } catch (err) {
    const hit = await c.match(key || req) || await c.match('./index.html') || await c.match('./');
    if (hit) return hit;
    throw err;
  }
}

self.addEventListener('fetch', e => {
  const req = e.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin === self.location.origin) {
    const rel = url.pathname.replace(new URL(self.registration.scope).pathname, '');
    if (VENDOR[rel]) {
      e.respondWith((async () => {
        const res = await fromCacheOrNet(new Request(VENDOR[rel], { mode: 'cors' }));
        // respuesta "propia" para que el navegador acepte el worker como del mismo origen
        return new Response(await res.blob(), { headers: { 'Content-Type': 'application/javascript' } });
      })());
      return;
    }
    // solo la página principal se guarda como "la app"; las copias antiguas (index-v1…) no la sustituyen
    if (req.mode === 'navigate') { e.respondWith(netFirst(req, rel === '' || rel === 'index.html' ? './index.html' : undefined)); return; }
    e.respondWith(netFirst(req));
    return;
  }
  if (req.url.startsWith(PDFJS) || url.hostname === 'cdn.jsdelivr.net') e.respondWith(fromCacheOrNet(req));
});
