// Only interval endpoints are generalized. The predicate's constants (for
// example the zero in f''(t) < 0) and all existing variable IDs stay fixed.
export function intervalExpansion(tree) {
  const used = new Set();
  function collect(node) {
    if (typeof node === 'string') used.add(node);
    else if (node && typeof node === 'object') Object.values(node).forEach(collect);
  }
  collect(tree);
  const digits = new Map();
  let next = 1;
  function rewrite(node, endpoint = false) {
    if (endpoint && typeof node === 'string' && /^\d+$/.test(node)) {
      if (!digits.has(node)) {
        while (used.has('$' + next)) next++;
        digits.set(node, '$' + next++);
      }
      return digits.get(node);
    }
    if (Array.isArray(node)) return node.map(child => rewrite(child));
    if (!node || typeof node !== 'object') return node;
    return Object.fromEntries(Object.entries(node).map(([head, args]) => {
      const interval = /^I[oc][oc]$/.test(head) && Array.isArray(args) && args.length === 2;
      return [head, interval ? args.map(arg => rewrite(arg, true)) : rewrite(args)];
    }));
  }
  const json = rewrite(tree);
  if (!digits.size) return null;
  function accepts(env) {
    const assigned = new Set();
    for (const [literal, variable] of digits) {
      const value = env.get(variable);
      if (value === literal) continue;
      if (typeof value !== 'string' || !/^\$\d+$/.test(value) || assigned.has(value)) return false;
      assigned.add(value);
    }
    return true;
  }
  return {json, accepts};
}

// Rewrite only the proposition, leaving binder domains and indices intact.
export function inequalityVariants(tree) {
  if (!tree || typeof tree !== 'object' || Array.isArray(tree)) return [];
  const [head] = Object.keys(tree);
  const args = tree[head];
  if (!Array.isArray(args) || args.length < 2) return [];
  if (head === 'All' || head === 'Any' || head === 'Imp') {
    return inequalityVariants(args.at(-1)).map(body => ({
      [head]: [...args.slice(0, -1), body],
    }));
  }
  const reverse = new Map([['Lt','Gt'], ['Gt','Lt'], ['Le','Ge'], ['Ge','Le']]).get(head);
  if (!reverse || args.length !== 2) return [];
  const [a, b] = args;
  return [{[reverse]: [b, a]}];
}

/**
 * Query expansions for similarity matching (see `searchLeanSimilar` in
 * server/leanInvertedIndex.js). Exact search keeps using the original query; these
 * variants only feed the separate "similarity" section.
 *
 * Sum/product binders are rewritten in the source because the search-JSON tree
 * cannot tell `∑ t ∈ _` from `∑ t ∈ s` (both become a `$n` hole), and rewriting
 * the source preserves binder structure and free-name numbering. The same rules
 * apply to `∏`.
 */

const BIG_OP = '[∑∏]';
const IDENT = String.raw`[\p{L}_][\p{L}\p{N}_'!?]*`;

/** `∑ t, f` / `∏ t, f` — a plain binder, immediately followed by the comma. */
const BINDER_PLAIN = new RegExp(`(${BIG_OP})\\s*(${IDENT})\\s*,`, 'gu');
/** `∑ t ∈ _, f` / `∏ t ∈ _, f` */
const BINDER_MEM = new RegExp(`(${BIG_OP})\\s*(${IDENT})\\s*∈\\s*_\\s*,`, 'gu');
/** `∑ t : _, f` / `∏ t : _, f` */
const BINDER_TYPE = new RegExp(`(${BIG_OP})\\s*(${IDENT})\\s*:\\s*_\\s*,`, 'gu');

/**
 * Source variants for the big-operator binder rewrites (`∑` and `∏`), in both
 * directions. The original expression is included first so the caller can
 * deduplicate by fingerprint.
 * @param {string} expr
 * @returns {string[]}
 */
export function binderQueryVariants(expr) {
  const variants = [expr];
  const push = (text) => {
    if (text !== expr && !variants.includes(text)) variants.push(text);
  };
  push(expr.replace(BINDER_PLAIN, (_, op, v) => `${op} ${v} ∈ _,`));
  push(expr.replace(BINDER_PLAIN, (_, op, v) => `${op} ${v} : _,`));
  push(expr.replace(BINDER_MEM, (_, op, v) => `${op} ${v},`));
  push(expr.replace(BINDER_TYPE, (_, op, v) => `${op} ${v},`));
  return variants;
}
