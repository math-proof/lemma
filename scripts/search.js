#!/usr/bin/env node
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import mysql from 'mysql2/promise';
import { getMysqlPool } from '../server/lean/fetchLemmaMysql.js';
import { searchJsonExact, searchLeanExact } from '../server/leanInvertedIndex.js';
import { latexToFingerprint } from '../server/parser/latexFingerprint.js';
import { compileFingerprintPattern, parseFingerprintPattern, patternHeads } from './lean/fingerprintPattern.js';
import { matchesSubtree } from '../server/leanSubtreeMatch.js';

const USAGE = "Usage: node scripts/search.js '<Lean expression>'\n" +
  "       node scripts/search.js --json '<JSON fingerprint>'\n" +
  "       node scripts/search.js --latex '<LaTeX expression>'\n" +
  "       node scripts/search.js --nlp '<words>'\n" +
  "       node scripts/search.js --path '<path token>'";

const NLP_LIMIT = 40;
const PATH_LIMIT = 100;
const MODES = new Set(['lean', 'latex', 'nlp', 'path']);
const FLAG_MODES = new Map([
  ['--json', 'json'],
  ['--latex', 'latex'],
  ['--nlp', 'nlp'],
  ['--path', 'path'],
]);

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

/** LaTeX source → fingerprint tree → the same imply hits as Lean search. */
export async function searchLatexPaths(expression, pool) {
  const json = latexToFingerprint(String(expression ?? ''));
  if (json == null || json === '') return [];
  const { hits } = await searchJsonExact(json, {
    pool, sections: ['imply'], limit: Number.MAX_SAFE_INTEGER,
  });
  return [...new Set(hits.map(hit => hit.module))];
}

/** Short excerpt around the first query word in a docstring. */
function docstringSnippet(text, query) {
  const src = String(text ?? '').replace(/\s+/g, ' ').trim();
  if (!src) return '';
  const q = String(query ?? '').trim();
  const folded = src.toLowerCase();
  const needles = [q, ...q.split(/\s+/)].map(s => s.trim()).filter(s => s.length > 0);
  let at = -1;
  let nlen = 0;
  for (const needle of needles) {
    const i = folded.indexOf(needle.toLowerCase());
    if (i >= 0) {
      at = i;
      nlen = needle.length;
      break;
    }
  }
  const width = 160;
  if (at < 0) return src.length > width ? src.slice(0, width) + '…' : src;
  const start = Math.max(0, at - 40);
  const end = Math.min(src.length, at + nlen + 80);
  return (start > 0 ? '…' : '') + src.slice(start, end) + (end < src.length ? '…' : '');
}

/**
 * Natural-language full text over `axiom.docstring`, best matches first.
 * Each row is one declaration. The same module may appear more than once.
 */
export async function searchDocstrings(pool, query, limit = NLP_LIMIT) {
  const [rows] = await pool.query(
    `SELECT l.module, d.lemma_id, d.text,
            MATCH(d.text) AGAINST (? IN NATURAL LANGUAGE MODE) AS score
       FROM docstring d
       JOIN lemma l ON l.id = d.id
      WHERE MATCH(d.text) AGAINST (? IN NATURAL LANGUAGE MODE)
      ORDER BY score DESC
      LIMIT ?`,
    [query, query, limit],
  );
  return rows.map(row => ({
    module: row.module,
    lemmaId: Number(row.lemma_id),
    snippet: docstringSnippet(row.text, query),
  }));
}

/** Case-insensitive substring of `lemma.module`. */
export async function searchModulePaths(pool, token, limit = PATH_LIMIT) {
  const [rows] = await pool.query(
    'SELECT module FROM lemma WHERE module LIKE ? ORDER BY module LIMIT ?',
    [likeLiteral(token), limit],
  );
  return rows.map(row => row.module);
}

/**
 * `node` keeps a `--` that follows the script name, so
 * `node scripts/search.js -- nlp 'words'` arrives as `['--', 'nlp', 'words']`.
 * One bare argument stays the original Lean-expression search.
 */
function parseArgs(args) {
  if (args.length === 1 && ['-h', '--help'].includes(args[0])) return { help: true };
  // `node scripts/search.js -- nlp 'words'` keeps the `--`. A bare `--` is not
  // the old one-argument Lean search.
  if (args[0] === '--') {
    const rest = args.slice(1);
    if (rest.length === 2 && MODES.has(rest[0]) && rest[1]?.trim()) {
      return { mode: rest[0], query: rest[1] };
    }
    return null;
  }
  if (FLAG_MODES.has(args[0])) {
    if (args.length !== 2 || !args[1]?.trim()) return null;
    return { mode: FLAG_MODES.get(args[0]), query: args[1] };
  }
  if (args.length === 1 && args[0]?.trim() && !args[0].startsWith('--')) {
    return { mode: 'lean', query: args[0] };
  }
  if (args.length === 2 && MODES.has(args[0]) && args[1]?.trim()) {
    return { mode: args[0], query: args[1] };
  }
  return null;
}

async function connectMysqlPool() {
  const shared = getMysqlPool();
  if (shared) return shared;
  const host = (process.env.MYSQL_HOST || '127.0.0.1').trim();
  const port = Number(process.env.MYSQL_PORT || 3306);
  const database = 'axiom';
  const candidates = [
    { user: 'prod', password: 'prod' },
    { user: 'user', password: 'user' },
  ];
  const failures = [];
  for (const { user, password } of candidates) {
    try {
      const conn = await mysql.createConnection({
        host, port, database, user, password, charset: 'utf8mb4', connectTimeout: 3000,
      });
      await conn.end();
      return mysql.createPool({
        host, port, database, user, password,
        waitForConnections: true,
        connectionLimit: 8,
        queueLimit: 0,
        enableKeepAlive: true,
        keepAliveInitialDelay: 0,
        multipleStatements: true,
      });
    } catch (error) {
      failures.push(`${user}@${host}:${port}: ${error.message}`);
    }
  }
  throw new Error(
    `MySQL connect failed for database '${database}' at ${host}:${port} (${failures.join('; ')}). ` +
    'Set MYSQL_HOST/MYSQL_PWD, or ensure prod/prod or user/user works.',
  );
}

async function main(args) {
  const parsed = parseArgs(args);
  if (!parsed) {
    console.error(USAGE);
    process.exitCode = 2;
    return;
  }
  if (parsed.help) {
    console.log(USAGE);
    return;
  }
  const pool = await connectMysqlPool();
  try {
    if (parsed.mode === 'json') {
      const pattern = parseFingerprintPattern(parsed.query);
      for (const row of await searchFingerprintModules(pool, pattern)) console.log(row.module);
    } else if (parsed.mode === 'lean') {
      for (const module of await searchLemmaPaths(parsed.query, pool)) console.log(module);
    } else if (parsed.mode === 'latex') {
      for (const module of await searchLatexPaths(parsed.query, pool)) console.log(module);
    } else if (parsed.mode === 'nlp') {
      for (const row of await searchDocstrings(pool, parsed.query)) {
        console.log(row.snippet ? row.module + '\t' + row.snippet : row.module);
      }
    } else {
      for (const module of await searchModulePaths(pool, parsed.query)) console.log(module);
    }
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
