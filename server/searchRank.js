import { similarityBatch } from './apted.js';
import { matchedFingerprint } from './leanInvertedIndex.js';
import { buildSearchPayload, rankQuery } from './lean/buildSearchPayload.js';

// Keep only the recent page snapshots needed by the after-paint request.
const pages = new Map();
function forget(key) {
  clearTimeout(pages.get(key)?.timer);
  pages.delete(key);
}
const keyOf = dict => JSON.stringify(Object.keys(dict).sort().map(k => [k, dict[k]]));

export function rememberPage(dict, { mode, data }) {
  const key = keyOf(dict);
  forget(key);
  if (!['lean', 'latex'].includes(mode) || !data.length) return null;
  const page = {
    query: data[0][rankQuery],
    hits: data.map(({module, section, lemmaId, latexId, match}) =>
      ({module, section, lemmaId, latexId, match})),
    candidates: data.map(hit => hit[matchedFingerprint]),
  };
  if (data.reduce((sum, hit) => sum + hit.len, 0) <= 256000) {
    if (pages.size >= 8) forget(pages.keys().next().value);
    pages.set(key, page);
    page.timer = setTimeout(() => pages.delete(key), 30000).unref();
  }
  return page;
}

export async function scorePage({query, hits, candidates}) {
  const scores = Array(hits.length).fill(null);
  // Isolate unsupported or oversized trees without losing the rest of a page.
  async function score(start, end) {
    try {
      const batch = await similarityBatch(query, candidates.slice(start, end));
      scores.splice(start, batch.length, ...batch);
    } catch (error) {
      if (!(error instanceof RangeError || error instanceof TypeError)) throw error;
      if (end - start <= 1) return;
      const mid = Math.floor((start + end) / 2);
      await score(start, mid);
      await score(mid, end);
    }
  }
  await score(0, hits.length);
  return {scores, hits};
}

export async function rankPage(dict, user) {
  if (!dict.q && !dict.lean) return {scores: [], hits: []};
  const page = pages.get(keyOf(dict)) ?? rememberPage(dict, await buildSearchPayload(dict, user));
  if (!page) return {scores: [], hits: []};
  return page.result ??= scorePage(page);
}
