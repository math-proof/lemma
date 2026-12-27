/**
 * Callee/caller import graphs for `hierarchy.vue`, including cycle tracebacks.
 */
import { getMysqlPool } from './fetchLemmaMysql.js';

/**
 * @param {string} module
 * @param {boolean} reverse true = who imports this module (callee view); false = this module's imports (caller view)
 */
export async function selectHierarchyFromDb(module, reverse) {
  const pool = getMysqlPool();
  if (!pool) return [];

  if (reverse) {
    const [rows] = await pool.query(
      `SELECT DISTINCT module FROM lemma
       WHERE JSON_CONTAINS(imports, JSON_QUOTE(CONCAT('Lemma.', ?)), '$')`,
      [module]
    );
    if (!Array.isArray(rows)) return [];
    return rows.map((/** @type {{ module: string }} */ r) => r.module);
  }

  const [rows] = await pool.query(
    'SELECT imports FROM lemma WHERE module = ? LIMIT 1',
    [module]
  );
  if (!Array.isArray(rows) || rows.length === 0) return [];
  return lemmaImports(rows[0].imports);
}

function lemmaImports(imports) {
  if (typeof imports === 'string') {
    try {
      imports = JSON.parse(imports);
    } catch {
      return [];
    }
  }
  if (!Array.isArray(imports)) return [];

  /** @type {string[]} */
  const out = [];
  for (const result of imports) {
    if (typeof result !== 'string') continue;
    const m = /^Lemma\.(.+)/.exec(result);
    if (m && m[1] !== 'Basic') out.push(m[1]);
  }
  return [...new Set(out)];
}

export async function hierarchyPreview(module, reverse) {
  const children = await selectHierarchyFromDb(module, reverse);
  if (!children.length) return [];
  const pool = getMysqlPool();
  // Reverse edges use exact, case-sensitive import names, just like JSON_CONTAINS.
  const [rows] = reverse
    ? await pool.query(
        `SELECT DISTINCT CAST(j.dep AS BINARY) AS dep
         FROM lemma l JOIN JSON_TABLE(l.imports, '$[*]'
           COLUMNS(dep TEXT PATH '$')) AS j ON TRUE
         WHERE CAST(j.dep AS BINARY) IN (?)`,
        [children.map(name => 'Lemma.' + name)])
    : await pool.query('SELECT module, imports FROM lemma WHERE module IN (?)', [children]);
  const expandable = new Set(reverse
    ? rows.map(row => row.dep.toString().slice('Lemma.'.length))
    : rows.filter(row => lemmaImports(row.imports).length).map(row => row.module));
  return children.map(module => ({ module, expandable: expandable.has(module) }));
}

/**
 * Adjacency list: node -> child modules.
 * @param {string} startNode
 * @param {boolean} reverse
 * @returns {Promise<Record<string, string[]>>}
 */
export async function establishHierarchyGraph(startNode, reverse) {
  /** @type {Record<string, string[]>} */
  const G = {};
  const processed = new Set();
  /** @type {string[]} */
  const queue = [startNode];
  const cache = new Map();

  while (queue.length > 0) {
    const node = queue.shift();
    if (!node || processed.has(node)) continue;
    processed.add(node);

    const cacheKey = `${reverse ? 'r' : 'f'}:${node}`;
    let children = cache.get(cacheKey);
    if (!children) {
      children = await selectHierarchyFromDb(node, reverse);
      cache.set(cacheKey, children);
    }

    for (const child of children) {
      queue.push(child);
      if (!G[node]) G[node] = [];
      if (!G[node].includes(child)) G[node].push(child);
    }
  }

  return G;
}

/**
 * @param {Record<string, string[]>} graph
 * @param {string} startKey
 * @param {string[]} parent path mutated while walking
 */
export function detectCycleTraceback(graph, startKey, parent) {
  const permanent = new Set();
  const temporary = new Set();

  function visitAndTraceback(n) {
    if (permanent.has(n)) return null;
    if (temporary.has(n)) return n;

    const children = graph[n];
    if (children != null && Array.isArray(children) && children.length > 0) {
      temporary.add(n);
      for (const m of children) {
        const node = visitAndTraceback(m);
        if (node != null) {
          parent.push(m);
          return node;
        }
      }
      temporary.delete(n);
    }

    permanent.add(n);
    return null;
  }

  visitAndTraceback(startKey);
}

/**
 * @param {string[]} parent
 * @param {string} module
 * @returns {string[] | null}
 */
export function buildHierarchyTraceback(parent, module) {
  if (!parent || parent.length === 0) return null;
  const cyclicProof = parent[0];
  let i = 1;
  for (; i < parent.length; i++) {
    if (parent[i] === cyclicProof) break;
  }
  const extended = [...parent, module];
  /** @type {string[]} */
  const traceback = [];
  for (let j = extended.length - 1; j >= i; j--) {
    traceback.push(extended[j]);
  }
  return traceback;
}
