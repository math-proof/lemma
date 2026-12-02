#!/usr/bin/env node
/** Prune Lean imports and maintain lemma.meta.callee. */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { spawnSync } from 'node:child_process';

const ROOT = path.dirname(path.dirname(fs.realpathSync(fileURLToPath(import.meta.url))));
const isLemma = name => name.startsWith('Lemma');
const normalize = name => name.replace(/^Lemma\./, '');
const read = file => fs.readFileSync(file, 'utf8').replace(/\r\n?/g, '\n');
const write = (file, text) => fs.writeFileSync(file, text, 'utf8');
const log = console.log;
const IMPORT = /^(?:(?:public|meta)\s+)*import\s+([\p{L}\p{N}_.']+)\s*$/u;
const source = name => path.join(ROOT, name.replaceAll('.', '/') + '.lean');
const isFile = file => fs.statSync(file, { throwIfNoEntry: false })?.isFile();
const sorted = values => [...values].sort((a, b) => Buffer.compare(Buffer.from(a), Buffer.from(b)));
const placeholders = values => values.map(() => '?').join(', ');
const names = imports => imports.map(([name]) => name);
const render = (prefix, imports, rest) => prefix + imports.map(([, line]) => line).join('') + rest;

function parseImports(content) {
  const lines = content.match(/[^\n\v\f\x1c-\x1e\x85\u2028\u2029]*(?:[\n\v\f\x1c-\x1e\x85\u2028\u2029]|$)/gu)
    .filter(Boolean);
  let i = 0;
  while (i < lines.length && ['', 'module'].includes(lines[i].trim())) i++;
  const prefix = lines.slice(0, i).join('');
  const imports = [];
  while (i < lines.length) {
    const match = IMPORT.exec(lines[i]);
    if (!match) break;
    imports.push([match[1], lines[i++]]);
  }
  return { prefix, imports, rest: lines.slice(i).join('') };
}

class ConnectError extends Error {}
let connection;

async function connect() {
  const { default: mysql } = await import('mysql2/promise');
  const env = process.env;
  const host = env.MYSQL_HOST?.trim() || '127.0.0.1';
  const port = Number(env.MYSQL_PORT ?? 3306);
  const base = { host, port, database: 'axiom', connectTimeout: 3000,
    charset: env.MYSQL_CHARSET ?? 'utf8mb4', rowsAsArray: true };
  const candidates = [['prod', 'prod'], ['user', 'user']];
  if (env.MYSQL_HOST?.trim() && env.MYSQL_PWD !== undefined) {
    candidates.unshift([env.MYSQL_USER || env.USER || env.USERNAME || 'prod', env.MYSQL_PWD]);
  }
  const errors = [];
  const tried = new Set();
  for (const [user, password] of candidates) {
    const key = JSON.stringify([user, password]);
    if (tried.has(key)) continue;
    tried.add(key);
    const config = { ...base, user, password };
    try {
      return await mysql.createConnection(config);
    } catch (err) {
      errors.push(user + '@' + host + ': ' + err.message);
      if (err.code !== 'ER_BAD_DB_ERROR') continue;
      try {
        const admin = await mysql.createConnection({ ...config, database: 'mysql' });
        try {
          await admin.query('CREATE DATABASE axiom');
        } finally {
          await admin.end();
        }
        return await mysql.createConnection(config);
      } catch (createError) {
        errors.push(user + '@' + host + ': create database failed: ' + createError.message);
      }
    }
  }
  throw new ConnectError("MySQL connect failed for database 'axiom' at " + host + ':' + port +
    ' (' + errors.join('; ') + '). Set MYSQL_HOST/MYSQL_PWD, or ensure prod/prod or user/user works ' +
    '(same fallbacks as scripts/echo.mjs).');
}

async function sql(query, params = []) {
  if (!connection) {
    connection = await connect();
    await connection.query('SET NAMES utf8mb4');
    await connection.query('SET CHARACTER SET utf8mb4');
  }
  const [rows] = await connection.execute(query, params);
  return rows;
}

function addEdge(graph, from, to) {
  if (!graph.has(from)) graph.set(from, new Set());
  graph.get(from).add(to);
}

const IMPORT_ROWS = "FROM lemma CROSS JOIN JSON_TABLE(imports, '$[*]' " +
  "COLUMNS (import VARCHAR(1024) PATH '$')) AS jt ";
const CALLEE = "JSON_EXTRACT(meta, '$.callee')";
const SET_CALLEE = "JSON_SET(IFNULL(meta, '{}'), '$.callee', ";

function decodeCallee(value) {
  const deps = typeof value === 'string' ? JSON.parse(value) : value;
  // Legacy callee objects use callee names as keys.
  return deps !== null && typeof deps === 'object' && !Array.isArray(deps) ? Object.keys(deps) : deps;
}

async function loadGraph() {
  const rows = await sql('SELECT DISTINCT module, jt.import ' + IMPORT_ROWS + 'WHERE jt.import IS NOT NULL');
  const graph = new Map();
  for (const [module, imp] of rows) {
    if (module && imp) addEdge(graph, module, normalize(imp));
  }
  return graph;
}

function computeReach(graph, starts = graph.keys()) {
  const reach = new Map();
  const visiting = new Set();
  for (const start of starts) {
    if (reach.has(start)) continue;
    const stack = [[start, false]];
    while (stack.length) {
      const [node, expanded] = stack.pop();
      if (expanded) {
        visiting.delete(node);
        const deps = new Set();
        for (const imp of graph.get(node) ?? []) {
          deps.add(imp);
          for (const dep of reach.get(imp) ?? []) deps.add(dep);
        }
        reach.set(node, deps);
      } else if (!reach.has(node) && !visiting.has(node)) {
        visiting.add(node);
        stack.push([node, true]);
        for (const imp of graph.get(node) ?? []) {
          if (!reach.has(imp)) stack.push([imp, false]);
        }
      }
    }
  }
  return reach;
}

function findCallers(module, graph) {
  const reverse = new Map();
  for (const [caller, imports] of graph) {
    for (const imp of imports) addEdge(reverse, imp, caller);
  }
  const callers = new Set();
  const queue = [module];
  for (let i = 0; i < queue.length; i++) {
    for (const caller of reverse.get(queue[i]) ?? []) {
      if (callers.has(caller)) continue;
      callers.add(caller);
      queue.push(caller);
    }
  }
  return callers;
}

async function updateMeta(modules, graph, reach) {
  const all = [...modules];
  for (let i = 0; i < all.length; i += 1000) {
    const batch = all.slice(i, i + 1000);
    const cases = batch.map(() => 'WHEN ? THEN CAST(? AS JSON)').join(' ');
    const params = batch.flatMap(module => {
      const deps = [...(reach.get(module) ?? [])].filter(dep => !graph.get(module)?.has(dep));
      return [module, JSON.stringify(sorted(deps))];
    });
    await sql('UPDATE lemma SET meta = ' + SET_CALLEE + 'CASE module ' + cases +
      ' END) WHERE module IN (' + placeholders(batch) + ')', [...params, ...batch]);
  }
}

async function updateModule(name) {
  const module = normalize(name);
  const graph = await loadGraph();
  const affected = findCallers(module, graph).add(module);
  log('updating ' + affected.size + ' module(s): ' + module + ' and its callers');
  await updateMeta(affected, graph, computeReach(graph, affected));
  log('updated meta.callee for ' + affected.size + ' module(s)');
}

async function rebuild() {
  const graph = await loadGraph();
  const reach = computeReach(graph);
  const modules = new Set((await sql('SELECT module FROM lemma')).map(([module]) => module));
  await updateMeta(modules, graph, reach);
  log('rebuilt meta.callee for ' + modules.size + ' module(s)');
}

const fileImports = new Map();

function fileDirect(module) {
  if (!fileImports.has(module)) {
    const deps = [];
    const file = source(module);
    if (isFile(file)) {
      for (const line of read(file).split('\n')) {
        const match = IMPORT.exec(line);
        if (match) deps.push(match[1]);
        else if (!['', 'module'].includes(line.trim()) && !line.startsWith('--')) break;
      }
    }
    fileImports.set(module, deps);
  }
  return fileImports.get(module);
}

function fileClosure(module) {
  const seen = new Set();
  const stack = [module];
  while (stack.length) {
    for (const dep of fileDirect(stack.pop())) {
      if (seen.has(dep)) continue;
      seen.add(dep);
      stack.push(dep);
    }
  }
  return seen;
}

async function syncPrune(module, kept, removed) {
  const rows = await sql('SELECT ' + CALLEE + ' FROM lemma WHERE module = ?', [module]);
  if (!rows.length) {
    log('note: ' + module + ' not in lemma table; DB update skipped (scripts/run.mjs will insert it)');
    return false;
  }
  const assignments = ['imports = ?'];
  const params = [JSON.stringify(names(kept))];
  const deps = decodeCallee(rows[0][0]);
  if (deps !== null) {
    const callee = new Set([...deps, ...removed].map(normalize));
    assignments.push('meta = ' + SET_CALLEE + 'CAST(? AS JSON))');
    params.push(JSON.stringify(sorted(callee)));
  }
  await sql('UPDATE lemma SET ' + assignments.join(', ') + ' WHERE module = ?', [...params, module]);
  log('updated lemma row for ' + module + ' (imports, meta.callee)');
  return true;
}

// Replace a repo-local umbrella with its direct imports. For a module
// header, only public children can replace a public dependency.
function narrowerImports(candidate, line) {
  const file = source(candidate);
  if (!isFile(file)) return [];
  const { prefix, imports } = parseImports(read(file));
  const modifiers = line.slice(0, line.indexOf('import'));
  if (/\bmeta\b/.test(modifiers)) return [];
  const publicOnly = /\bpublic\b/.test(modifiers) && /^\s*module\s*$/m.test(prefix);
  return imports
    .filter(([, childLine]) => !/\bmeta\b/.test(childLine) &&
      (!publicOnly || /^public\s+import\b/.test(childLine)))
    .map(([child]) => child);
}

const importLine = /^(\s*)((?:(?:public|meta)[ \t]+)*import)[ \t]+([\p{L}\p{N}_.'₀-₉]+)(?:[ \t]*--.*)?[ \t]*\r?$/u;

export function importEntries(source) {
  return source.split("\n").flatMap((line, index) => {
    const match = importLine.exec(line);
    return match ? [{ index, prefix: match[2], module: match[3], line }] : [];
  });
}

/**
 * The crack-down algorithm is greedy import minimization with dependency
 * expansion. It tries deleting an import first. If deletion fails, it tries
 * replacing a repo-local umbrella import, which groups several modules, with
 * its direct dependencies. Later passes can remove the children the file
 * does not need.
 *
 * The algorithm is greedy because it accepts the first edit that passes
 * the caller's validation and repeats until no supported edit succeeds.
 */
export function minimizeImports(source, accepts, { dependencies = () => [], keep = () => false } = {}) {
  // A rejected deletion can succeed after another edit changes the available imports.
  for (;;) {
    const imports = importEntries(source);
    let changed = false;
    for (const entry of imports) {
      if (keep(entry)) continue;
      const replace = modules => {
        const lines = source.split("\n");
        lines.splice(entry.index, 1, ...modules.map(module => `${entry.prefix} ${module}`));
        const trial = lines.join("\n");
        if (!accepts(trial)) return false;
        source = trial;
        return true;
      };
      if (replace([])) {
        changed = true;
        break;
      }
      const deps = dependencies(entry);
      if (!deps?.length || deps.includes(entry.module)) continue;
      const duplicates = new Set(imports.filter(other => other.prefix === entry.prefix).map(other => other.module));
      const replacement = [...new Set(deps)].filter(module => !duplicates.has(module));
      if (replacement.length && replace(replacement)) {
        changed = true;
        break;
      }
    }
    if (!changed) return source;
  }
}

async function pruneUnused(file, rel, module, imports, prefix, rest, dryRun) {
  if (!imports.length) return;
  const original = render(prefix, imports, rest);
  let current;
  const tmp = path.join(ROOT, 'tmp');
  fs.mkdirSync(tmp, { recursive: true });
  const dir = fs.mkdtempSync(path.join(tmp, 'prune_import_'));
  const probe = path.join(dir, path.basename(file));
  const checked = new Map();
  const compiles = body => {
    if (checked.has(body)) return checked.get(body);
    write(probe, body);
    const result = spawnSync('lake', ['env', 'lean', probe], {
      cwd: ROOT, encoding: 'utf8', maxBuffer: 20 * 1024 * 1024,
    });
    if (result.error || result.signal || result.status == null) {
      throw new Error(result.error?.message ?? `Lean terminated: ${result.signal}`);
    }
    const ok = result.status === 0;
    checked.set(body, ok);
    return ok;
  };
  try {
    if (!compiles(original)) throw new Error(`Original file failed the Lean probe: ${rel}`);
    current = minimizeImports(original, compiles, {
      dependencies: entry => {
        const children = narrowerImports(entry.module, entry.line);
        return children.some(child => child === module || child === 'Lemma.' + module ||
          fileClosure(child).has(entry.module)) ? [] : children;
      },
    });
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }

  if (current === original) {
    log('unused imports: no supported import changes');
  } else if (dryRun) {
    log(`dry-run: final imports for ${rel}\n${importEntries(current).map(entry => entry.line.trim()).join('\n')}`);
  } else {
    write(file, current);
    const kept = importEntries(current).map(entry => [entry.module, entry.line]);
    if (isLemma(rel.replaceAll('/', '.')) && await syncPrune(module, kept, [])) await updateModule(module);
    log(`updated imports in ${rel}`);
  }
}

async function processFile(file, { dryRun }) {
  const content = read(file);
  const relative = path.relative(ROOT, file);
  if (relative === '..' || relative.startsWith('..' + path.sep) || path.isAbsolute(relative)) {
    throw new Error(file + ' is outside the repository');
  }
  const rel = relative.split(path.sep).join('/');
  const module = normalize(rel.slice(0, -'.lean'.length).replaceAll('/', '.'));
  const { imports, prefix, rest } = parseImports(content);
  await pruneUnused(file, rel, module, imports, prefix, rest, dryRun);
}

const USAGE = 'usage: prune_import.mjs [-h] [--dry-run] [--update MODULE] [--rebuild] [lean_file]';
const OPTIONS = new Map([
  ['--help', 'help'], ['--dry-run', 'dryRun'],
  ['--update', 'update'], ['--rebuild', 'rebuild'],
]);
class UsageError extends Error {}

function parseArgs(args) {
  const options = {};
  let positional = false;
  for (let i = 0; i < args.length; i++) {
    const arg = args[i];
    if (!positional && arg === '--') {
      positional = true;
      continue;
    }
    if (positional || !arg.startsWith('-') || arg === '-' || /^-\d+(?:\.\d+)?$/.test(arg)) {
      if (options.file !== undefined) throw new UsageError('unrecognized arguments: ' + arg);
      options.file = arg;
      continue;
    }
    const equals = arg.indexOf('=');
    const flag = equals < 0 ? arg : arg.slice(0, equals);
    const matches = flag === '-h' ? ['--help'] : [...OPTIONS.keys()].filter(option => option.startsWith(flag));
    if (matches.length !== 1) throw new UsageError('unrecognized arguments: ' + arg);
    const [option] = matches;
    if (option === '--update') {
      const value = equals < 0 ? args[++i] : arg.slice(equals + 1);
      if (value === undefined || (equals < 0 && /^-(?!\d|$)/.test(value))) {
        throw new UsageError('argument --update: expected one argument');
      }
      options.update = value;
    } else {
      if (equals >= 0) throw new UsageError('argument ' + option + ': ignored explicit argument ' + arg.slice(equals + 1));
      if (option === '--help') return { help: true };
      options[OPTIONS.get(option)] = true;
    }
  }
  return options;
}

async function main() {
  const options = parseArgs(process.argv.slice(2));
  if (options.help) {
    log(USAGE + '\n\nCompile-check import deletions and narrower local replacements.\n\n' +
      '  lean_file       path to a .lean file\n' +
      '  -h, --help      show this help message and exit\n' +
      '  --dry-run       analyze but do not write the file\n' +
      '  --update MODULE incrementally update meta.callee for a changed module and its callers\n' +
      '  --rebuild       recompute meta.callee for every module from current direct imports');
    return;
  }
  try {
    if (options.rebuild) {
      await rebuild();
    } else if (options.update) {
      await updateModule(options.update);
    } else {
      let name = options.file;
      if (!name) {
        const { createInterface } = await import('node:readline');
        const input = createInterface({ input: process.stdin, output: process.stdout });
        process.stdout.write('Lean file path: ');
        try {
          for await (const line of input) {
            name = line.trim();
            break;
          }
        } finally {
          input.close();
        }
      }
      if (!name) throw new UsageError('no lean file provided');
      const candidate = path.resolve(ROOT, name);
      if (!fs.existsSync(candidate)) throw new UsageError('file not found: ' + candidate);
      await processFile(fs.realpathSync(candidate), options);
    }
  } catch (err) {
    if (!(err instanceof ConnectError)) throw err;
    console.error('error: ' + err.message);
    if (options.dryRun && !options.rebuild && !options.update) {
      console.error('dry-run: cannot analyze Lemma imports without MySQL (file left unchanged)');
    }
    process.exitCode = 1;
  } finally {
    await connection?.end();
  }
}

const entryPoint = process.argv[1];
if (entryPoint && fs.existsSync(entryPoint) &&
  pathToFileURL(fs.realpathSync(entryPoint)).href === import.meta.url) {
  try {
    await main();
  } catch (err) {
    if (!(err instanceof UsageError)) throw err;
    console.error(USAGE + '\nprune_import.mjs: error: ' + err.message);
    process.exitCode = 2;
  }
}

