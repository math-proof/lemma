#!/usr/bin/env node
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { getMysqlPool } from '../server/lean/fetchLemmaMysql.js';
import { searchLeanExact } from '../server/leanInvertedIndex.js';
import { compileFingerprintPattern, parseFingerprintPattern, patternHeads } from '../server/lean/fingerprintPattern.js';
import { matchesSubtree } from '../server/leanSubtreeMatch.js';

const USAGE = "Usage: node scripts/search.js '<Lean expression>'\n" +
  "       node scripts/search.js --json '<JSON fingerprint>'";

function likeLiteral(text) {
  return '%' + String(text).replace(/[\\%_]/g, (ch) => '\\' + ch) + '%';
}

function fingerprintTree(value) {
  if (value == null || typeof value === 'object') return value;
  if (typeof value !== 'string') return null;
  const text = value.trim();
  if (!text.startsWith('{') && !text.startsWith('[')) return null;
  try {
    return JSON.parse(text);
  } catch {
    return null;
  }
}

/**
 * Subtree search. `"_"` matches one subtree, so `{"Pow":["_","2"]}` is Pow(_2).
 * `"/[2-4]/"` matches a string leaf in that range. `$n` is a repeated hole.
 * The pattern matches anywhere inside a stored fingerprint.
 */
export async function searchFingerprintModules(pool, pattern) {
  const heads = patternHeads(pattern);
  const query = compileFingerprintPattern(pattern);
  const where = heads.map(() => 'CAST(f.fingerprint AS CHAR) LIKE ? ESCAPE \'\\\\\'').join(' AND ');
  const [rows] = await pool.execute(
    `SELECT l.module, f.fingerprint
       FROM fingerprint f JOIN lemma l ON l.id = f.id
      ${where ? 'WHERE ' + where : ''}`,
    heads.map(likeLiteral),
  );
  const counts = new Map();
  for (const row of rows) {
    const tree = fingerprintTree(row.fingerprint);
    if (!matchesSubtree(query, tree)) continue;
    counts.set(row.module, (counts.get(row.module) ?? 0) + 1);
  }
  return [...counts.entries()]
    .sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0))
    .map(([module, matches]) => ({ module, matches }));
}

function independentWildcards(expression) {
  let prefix = '_searchWildcard';
  while (expression.includes(prefix)) prefix += 'X';
  let next = 0;
  // The search parser gives each free name its own numbered hole. Give each
  // standalone underscore a fresh name while preserving quoted text and names.
  const token = /"(?:\\[\s\S]|[^"\\])*"|«[^»]*»|--[^\n]*|(?<![\p{L}\p{Nd}\p{M}_'!?.₀-₉])_(?![\p{L}\p{Nd}\p{M}_'!?.₀-₉])/gu;
  return expression.replace(token, match => match === '_' ? prefix + next++ : match);
}

export async function searchLemmaPaths(expression, pool) {
  const query = independentWildcards(expression);
  const { hits } = await searchLeanExact(query, {
    pool, sections: ['imply'], limit: Number.MAX_SAFE_INTEGER,
  });
  return [...new Set(hits.map(hit => hit.module))];
}

async function main(args) {
  if (args.length === 1 && ['-h', '--help'].includes(args[0])) {
    console.log(USAGE);
    return;
  }
  const jsonMode = args[0] === '--json';
  const input = jsonMode ? args[1] : args[0];
  if (args.length !== (jsonMode ? 2 : 1) || !input?.trim() || (!jsonMode && input.startsWith('--'))) {
    console.error(USAGE);
    process.exitCode = 2;
    return;
  }
  const pattern = jsonMode ? parseFingerprintPattern(input) : null;
  const pool = getMysqlPool();
  if (!pool) throw new Error('MySQL is not configured');
  try {
    const modules = jsonMode
      ? (await searchFingerprintModules(pool, pattern)).map(row => row.module)
      : await searchLemmaPaths(input, pool);
    for (const module of modules) console.log(module);
  } finally {
    await pool.end();
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main(process.argv.slice(2)).catch(error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}
