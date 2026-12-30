import { createRequire } from 'node:module';

const require = createRequire(import.meta.url);
let addon;

// Tags keep an operator, an application and a literal with the same spelling distinct.
function encode(value, budget, depth = 0) {
  if (++budget.nodes > 1024 || depth > 128)
    throw new RangeError('Fingerprint exceeds 1024 nodes or depth 128');
  if (typeof value === 'string' && value.length) return ['leaf:' + value];
  if (Number.isFinite(value)) return ['number:' + value];
  let label, children;
  if (Array.isArray(value)) {
    if (!value.length) throw new TypeError('Empty application');
    label = 'application';
    children = value;
  } else {
    const keys = value && typeof value === 'object' ? Object.keys(value) : [];
    if (keys.length !== 1 || !keys[0] || !Array.isArray(value[keys[0]]))
      throw new TypeError('Expected a fingerprint leaf, application or one operator with ordered arguments');
    label = 'operator:' + keys[0];
    children = value[keys[0]];
  }
  const tree = [label];
  for (const child of children) tree.push(encode(child, budget, depth + 1));
  return tree;
}

/** Ordered APTED scores. No wildcard binding, algebraic rewrites or variable renaming.
 * Score = 1 - editDistance / (querySize * deletion + candidateSize * insertion).
 * Build with bash server/apted/build.sh before first use.
 */
export async function similarityBatch(queryFingerprint, candidateFingerprints,
  { insertion = 1, deletion = 1, rename = 1 } = {}) {
  if (!Array.isArray(candidateFingerprints)) throw new TypeError('Expected a candidate array');
  for (const cost of [insertion, deletion, rename]) {
    if (!Number.isFinite(cost) || cost < 1e-6 || cost > 1e6)
      throw new RangeError('Edit costs must be finite numbers from 1e-6 to 1e6');
  }
  const query = encode(queryFingerprint, {nodes: 0});
  const scores = [];
  for (let i = 0; i < candidateFingerprints.length; i += 64) {
    const batch = [query];
    for (const candidate of candidateFingerprints.slice(i, i + 64))
      batch.push(encode(candidate, {nodes: 0}));
    addon ??= require('../tmp/apted-build/apted.node');
    scores.push(...await addon.batch(batch, insertion, deletion, rename));
  }
  return scores;
}
