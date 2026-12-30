import { Worker } from 'node:worker_threads';
import { timingSafeEqual } from 'node:crypto';
import { readFileSync, statSync } from 'node:fs';
import { homedir } from 'node:os';
import { join } from 'node:path';
import express from 'express';

const readImage = express.raw({ type: ['image/png', 'image/jpeg'], limit: '4mb', inflate: false });
const png = Buffer.from('89504e470d0a1a0a', 'hex');
const jpeg = Buffer.from('ffd8ff', 'hex');

function allowedOrigin(req, development) {
  const { host, origin } = req.headers;
  const site = req.headers['sec-fetch-site'];
  if (!host || !origin || (site && site !== 'same-origin')) return false;
  if (development) {
    return /^(?:localhost|127\.0\.0\.1|\[::1\])(?::\d+)?$/.test(host)
      && origin === req.protocol + '://' + host;
  }
  return /^(?:www\.)?lemma\.cn$/.test(host)
    && (origin === 'https://' + host || origin === 'http://' + host);
}

// Load on first use. Keep the single inference slot occupied until a timed-out
// worker has actually stopped, even if the HTTP response has already returned.
export function createRecognizer(spawn = () => new Worker(new URL('./ocrWorker.js', import.meta.url)), timeoutMs = 90000) {
  let worker, pending;
  function start() {
    const thread = spawn();
    thread.on('message', result => {
      if (thread !== worker || !pending) return;
      clearTimeout(pending.timer);
      pending.resolve(result);
      pending = null;
      thread.unref();
    });
    thread.on('error', error => console.error('[ocr]', error.message));
    thread.on('exit', code => {
      if (thread !== worker) return;
      worker = null;
      if (pending) {
        clearTimeout(pending.timer);
        pending.reject(new Error('OCR worker exited with code ' + code));
        pending = null;
      }
    });
    return thread;
  }
  return async image => {
    if (pending) return {status: 429};
    worker ??= start();
    worker.ref();
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        reject(new DOMException('OCR timed out', 'TimeoutError'));
        worker.terminate();
      }, timeoutMs);
      pending = {resolve, reject, timer};
      try {
        worker.postMessage(image);
      } catch (error) {
        clearTimeout(timer);
        pending = null;
        worker.unref();
        reject(error);
      }
    });
  };
}

const recognizeImage = createRecognizer();

const validToken = token => typeof token === 'string' && /^[0-9a-f]{64}$/i.test(token);

function authorized(req, token) {
  if (!validToken(token) || req.headers.origin || req.headers['sec-fetch-site']) return false;
  const actual = Buffer.from(req.headers.authorization || '');
  const expected = Buffer.from('Bearer ' + token);
  return actual.length === expected.length && timingSafeEqual(actual, expected);
}

export function remoteRecognizer({url, token}, request = fetch) {
  const endpoint = new URL(url);
  const tunnel = endpoint.protocol === 'http:' && endpoint.hostname === '127.0.0.1' && endpoint.port;
  if ((!tunnel && endpoint.protocol !== 'https:') || endpoint.username || endpoint.password ||
      endpoint.search || endpoint.hash || endpoint.pathname !== '/lean/ocr' || !validToken(token))
    throw new Error('Invalid remote OCR configuration');
  return async image => {
    const response = await request(endpoint, {
      method: 'POST', body: image, redirect: 'error', signal: AbortSignal.timeout(90000),
      headers: {
        Authorization: 'Bearer ' + token,
        'Content-Type': image[0] === 137 ? 'image/png' : 'image/jpeg',
      },
    });
    if (!response.ok) {
      await response.body?.cancel();
      return {status: response.status};
    }
    const {latex, seconds, truncated} = await response.json();
    return {status: response.status, latex, seconds, truncated};
  };
}

function developmentRecognizer() {
  const file = join(homedir(), '.config', 'lemma', 'ocr-remote.json');
  try {
    const info = statSync(file);
    if (!info.isFile() || (info.mode & 0o077) || info.uid !== process.getuid())
      throw new Error('Unsafe OCR config permissions');
    return remoteRecognizer(JSON.parse(readFileSync(file, 'utf8')));
  } catch (error) {
    if (error.code === 'ENOENT') return recognizeImage;
    console.error('[ocr] Check remote configuration and file permissions');
    return async () => ({status: 503});
  }
}

export function createOcrHandler({ development, recognize, token = process.env.OCR_API_TOKEN }) {
  recognize ??= development ? developmentRecognizer() : recognizeImage;
  const clients = new Map();
  let reset = 0;
  let uploading = 0;
  let processing = false;
  return (req, res) => {
    res.set('Cache-Control', 'no-store');
    const fail = (status, detail) => res.status(status).json({ detail });
    const permitted = req.headers.authorization !== undefined
      ? !development && authorized(req, token)
      : allowedOrigin(req, development);
    if (!permitted) return fail(403, 'Paste an image on the search page.');
    const type = req.is('image/png', 'image/jpeg');
    if (!type) return fail(415, 'Use a PNG or JPEG image.');
    const now = Date.now();
    if (now >= reset) {
      clients.clear();
      reset = now + 60000;
    }
    const ip = req.socket.remoteAddress;
    const count = clients.get(ip) || 0;
    if (count >= 12 || (!count && clients.size >= 4096))
      return fail(429, 'Too many images. Try again in a minute.');
    clients.set(ip, count + 1);
    if (processing || uploading >= 3) return fail(429, 'OCR busy. Try again shortly.');
    uploading++;
    const timeout = setTimeout(() => req.destroy(), 15000);
    readImage(req, res, async error => {
      clearTimeout(timeout);
      uploading--;
      if (processing) return fail(429, 'OCR busy. Try again shortly.');
      processing = true;
      try {
        if (error?.status === 413) return fail(413, 'Choose an image under 4 MiB.');
        if (error || !Buffer.isBuffer(req.body)) return fail(400, 'Invalid image upload.');
        const signature = type === 'image/png' ? png : jpeg;
        if (!req.body.subarray(0, signature.length).equals(signature))
          return fail(400, 'Invalid PNG or JPEG.');
        const {status, ...data} = await recognize(req.body);
        if (status === 429) return fail(429, 'OCR busy. Try again shortly.');
        if (status === 400 || status === 413)
          return fail(status, 'Choose a PNG or JPEG up to 4 megapixels.');
        if (status !== 200 || typeof data?.latex !== 'string' || !Number.isFinite(data.seconds))
          return fail(502, 'Recognition failed. Try a smaller crop.');
        res.json({ latex: data.latex, seconds: data.seconds, truncated: data.truncated === true });
      } catch (error) {
        if (error.name === 'TimeoutError') return fail(504, 'Recognition timed out. Try a smaller crop.');
        return fail(503, 'Image recognition is unavailable. Try again later.');
      } finally {
        processing = false;
      }
    });
  };
}
