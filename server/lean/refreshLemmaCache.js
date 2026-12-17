/**
 * Lightweight MySQL cache refresh for `?lemma=` page loads.
 *
 * Staleness heuristic: source mtime newer than the stored `meta.revision`,
 * with missing row or revision treated as stale. A stale row is rebuilt with
 * the default `scripts/render.js` path (no Echo): imports, given/imply,
 * metadata and fingerprints, proofs left null. `POST request/proof` falls back
 * to the source render when the stored row has no proofs.
 */
import fs from 'node:fs/promises';
import { render2vueFromSource } from './index.js';
import { replaceLemmaRow } from './replaceLemmaRow.js';
import { fetchLemmaCacheMetaFromMysql, getMysqlPool } from './fetchLemmaMysql.js';
import { stripDeclFolderPrefix } from './modulePath.js';

/** @type {Map<string, Promise<{ stale: boolean, code: object | null }>>} */
const inFlight = new Map();

/**
 * @param {{ revision?: number | null } | null} meta stored row metadata, null when missing
 * @param {number} sourceMtimeMs
 */
export function isLemmaCacheStale(meta, sourceMtimeMs) {
  if (!meta) return true;
  const revision = Number(meta.revision ?? 0);
  if (!Number.isFinite(revision) || revision <= 0) return true;
  return sourceMtimeMs > revision;
}

/**
 * Rebuild one lemma row from source with the lightweight (no Echo) render.
 * @param {string} module
 * @param {string} abs
 * @param {{ user?: string }} [opts]
 * @returns {Promise<object | null>} page payload, or null on failure
 */
export async function refreshLemmaCacheFromSource(module, abs, { user } = {}) {
  const pool = getMysqlPool();
  if (!pool) return null;
  const startedAt = Date.now();
  try {
    const source = await fs.readFile(abs, 'utf8');
    const code = render2vueFromSource(source, { proof: false });
    code.module = stripDeclFolderPrefix(module);
    if (user) code.user = user;
    const conn = await pool.getConnection();
    try {
      await replaceLemmaRow(conn, module, code, abs, startedAt);
    } finally {
      conn.release();
    }
    return code;
  } catch (e) {
    console.warn('[lemma cache refresh]', module, e?.message || e);
    return null;
  }
}

/**
 * `?lemma=` page-load hook: await one lightweight refresh when the cached row
 * is stale. `stale` says whether the cache needed a refresh (including check
 * errors); `code` is the rendered payload when the refresh succeeded.
 * @param {string} module
 * @param {string} abs
 * @param {{ user?: string }} [opts]
 * @returns {Promise<{ stale: boolean, code: object | null }>}
 */
export async function refreshLemmaCacheIfStale(module, abs, opts = {}) {
  const pool = getMysqlPool();
  if (!pool) return { stale: false, code: null };
  const pending = inFlight.get(module);
  if (pending) return pending;
  const task = (async () => {
    try {
      const [stat, meta] = await Promise.all([
        fs.stat(abs),
        fetchLemmaCacheMetaFromMysql(module),
      ]);
      if (!isLemmaCacheStale(meta, stat.mtimeMs)) return { stale: false, code: null };
      return { stale: true, code: await refreshLemmaCacheFromSource(module, abs, opts) };
    } catch (e) {
      console.warn('[lemma cache check]', module, e?.message || e);
      return { stale: true, code: null };
    }
  })();
  inFlight.set(module, task);
  try {
    return await task;
  } finally {
    inFlight.delete(module);
  }
}
