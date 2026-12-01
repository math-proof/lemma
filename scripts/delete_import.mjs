#!/usr/bin/env node
/** Prune Lean imports and maintain lemma.meta.callee. */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';

const ROOT = path.dirname(path.dirname(fs.realpathSync(fileURLToPath(import.meta.url))));
const isLemma = name => name.startsWith('Lemma');
const normalize = name => name.replace(/^Lemma\./, '');
const read = file => fs.readFileSync(file, 'utf8').replace(/\r\n?/g, '\n');
const write = (file, text) => fs.writeFileSync(file, text, 'utf8');
const log = console.log;
const IMPORT = /^(?:(?:public|meta)\s+)*import\s+([\p{L}\p{N}_.']+)\s*$/u;
const BREAK = /[\n\v\f\x1c-\x1e\x85\u2028\u2029]/u;
const SYNTAX = ['Syntax.', 'Macro.', 'Notation.'];
const LOCAL = ['Lemma', 'Def.', 'Theorem.', 'Instance.', 'Class.', 'Structure.', 'Abbrev.',
  'Inductive.', 'Initialize.', ...SYNTAX];
const startsWithAny = (name, prefixes) => prefixes.some(prefix => name.startsWith(prefix));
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

async function loadDeps(modules) {
  const direct = new Map();
  const indirect = new Map();
  const unknown = new Set();
  if (!modules.length) return { direct, indirect, unknown };

  const originals = new Map(modules.map(m => [normalize(m), m]));
  const keys = [...originals.keys()];
  const where = 'WHERE module IN (' + placeholders(keys) + ')';
  const rows = await sql('SELECT module, jt.import ' + IMPORT_ROWS + where + ' AND jt.import IS NOT NULL', keys);
  for (const [module, imp] of rows) {
    if (module && imp) addEdge(direct, originals.get(module), imp);
  }
  const meta = await sql('SELECT module, ' + CALLEE + ' FROM lemma ' + where, keys);
  const seen = new Set();
  const siblings = new Set(modules);
  for (const [module, value] of meta) {
    const original = originals.get(module);
    seen.add(original);
    const deps = decodeCallee(value);
    if (deps === null) {
      unknown.add(original);
      continue;
    }
    for (const dep of deps) {
      const prefixed = 'Lemma.' + normalize(dep);
      if (siblings.has(prefixed)) addEdge(indirect, original, prefixed);
    }
  }
  for (const module of modules) {
    if (!seen.has(module)) unknown.add(module);
  }
  return { direct, indirect, unknown };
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

function enrichUnknown(modules, { direct, indirect, unknown }) {
  const siblings = new Set(modules);
  for (const module of unknown) {
    for (const dep of fileDirect(module)) {
      if (dep !== module && siblings.has(dep)) addEdge(direct, module, dep);
    }
    for (const dep of fileClosure(module)) {
      if (dep !== module && siblings.has(dep) && !direct.get(module)?.has(dep)) {
        addEdge(indirect, module, dep);
      }
    }
  }
}

function redundantLemmaImports(modules, { direct, indirect, unknown }) {
  const redundant = new Set();
  for (let i = 0; i < modules.length; i++) {
    const a = modules[i];
    for (let j = i + 1; j < modules.length; j++) {
      const b = modules[j];
      if (direct.get(a)?.has(b) || indirect.get(a)?.has(b)) {
        if (!unknown.has(a) || direct.get(a)?.has(b)) redundant.add(b);
      } else if (direct.get(b)?.has(a) || indirect.get(b)?.has(a)) {
        if (!unknown.has(b) || direct.get(b)?.has(a)) redundant.add(a);
      }
    }
  }
  return modules.filter(m => redundant.has(m));
}

function redundantFileImports(imports) {
  const modules = [...new Set(names(imports))];
  const closures = new Map();
  return modules.filter(b => startsWithAny(b, LOCAL) && modules.some(a => {
    if (a === b || (isLemma(a) && isLemma(b))) return false;
    if (!closures.has(a)) closures.set(a, fileClosure(a));
    return closures.get(a).has(b);
  }));
}

const PUNCTUATION = new Set(['∞', '<', '>', '=', '|', ',', ':', ';', '(', ')', '[', ']', '{', '}']);

function usedInBody(module, body) {
  const bare = normalize(module);
  const short = bare.split('.').slice(1).join('.');
  if ((bare && body.includes(bare)) || (short && body.includes(short))) return true;
  if (!startsWithAny(module, SYNTAX)) return false;

  const file = source(module);
  if (!isFile(file)) return true;
  const atoms = [];
  for (const [, atom] of read(file).matchAll(/"((?:\\[^\n]|[^"\\])*)"/g)) {
    const stripped = atom.trim();
    if (!stripped || PUNCTUATION.has(stripped)) continue;
    if (/[^\x00-\x7f]/.test(atom) || (atom.includes('[') && /[a-z]/i.test(atom))) atoms.push(atom);
  }
  return !atoms.length || atoms.some(atom => body.includes(atom));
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

function pruneList(imports, redundant) {
  const seen = new Set(redundant);
  return imports.filter(([module]) => {
    if (seen.has(module)) return false;
    seen.add(module);
    return true;
  });
}

async function pruneUnused(file, rel, module, imports, prefix, rest, dryRun) {
  const candidates = [...new Set(names(imports).filter(m => !isLemma(m)))];
  if (!candidates.length) {
    log('unused imports: no non-Lemma import candidates');
    return;
  }

  log('checking ' + candidates.length + ' non-Lemma import(s) for ' + rel + ' with lake env lean ...');
  let current = imports;
  const removed = [];
  const tmp = path.join(ROOT, 'tmp');
  fs.mkdirSync(tmp, { recursive: true });
  const dir = fs.mkdtempSync(path.join(tmp, 'delete_import_'));
  try {
    const probe = path.join(dir, path.basename(file));
    const diagnostics = path.join(dir, 'compiler.log');
    for (const candidate of candidates) {
      const trial = current.filter(([m]) => m !== candidate);
      write(probe, render(prefix, trial, rest));
      log('  import ' + candidate + ': testing removal ...');
      const fd = fs.openSync(diagnostics, 'w');
      let result;
      try {
        result = spawnSync('lake', ['env', 'lean', probe], { cwd: ROOT, stdio: ['inherit', fd, fd] });
      } finally {
        fs.closeSync(fd);
      }
      if (result.error) {
        console.error('error: could not run lake env lean: ' + result.error.message);
        console.error('warning: unused-import compile checks stopped; all unverified imports were kept');
        break;
      }
      if (result.status === 0) {
        current = trial;
        removed.push(candidate);
        log('    unused: compile succeeded');
      } else {
        log('    needed: compile failed; keeping import');
        const output = read(diagnostics).trim();
        if (output) {
          for (const line of output.split(BREAK).slice(-8)) log('      ' + line);
        }
      }
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }

  if (removed.length) {
    log('unused imports (compile-verified):');
    for (const candidate of removed) log('  import ' + candidate);
  } else {
    log('unused imports: no imports can be removed');
  }
  if (dryRun) {
    log('dry-run: would remove ' + removed.length + ' unused import(s) from ' + rel);
  } else if (removed.length) {
    write(file, render(prefix, current, rest));
    log('removed ' + removed.length + ' unused import(s) from ' + rel);
    if (await syncPrune(module, current, [])) await updateModule(module);
    log('note: re-run \x60node scripts/echo.mjs ' + rel + '\x60 after this import removal');
  }
}

async function processFile(file, { dryRun, unused }) {
  const content = read(file);
  const relative = path.relative(ROOT, file);
  if (relative === '..' || relative.startsWith('..' + path.sep) || path.isAbsolute(relative)) {
    throw new Error(file + ' is outside the repository');
  }
  const rel = relative.split(path.sep).join('/');
  const module = normalize(rel.slice(0, -'.lean'.length).replaceAll('/', '.'));
  let { imports, prefix, rest } = parseImports(content);
  const lemmaModules = names(imports).filter(isLemma);
  log('checking ' + lemmaModules.length + ' Lemma imports for ' + rel + ' ...');
  const deps = await loadDeps(lemmaModules);
  if (deps.unknown.size) {
    log('warning: ' + deps.unknown.size + ' import(s) have unknown meta.callee (run --update first); ' +
      'using file-closure for those, and not dropping siblings on incomplete transitive data');
    for (const name of deps.unknown) log('  ' + name);
    enrichUnknown(lemmaModules, deps);
  }

  let redundant = redundantLemmaImports(lemmaModules, deps);
  redundant.push(...redundantFileImports(imports).filter(m => !redundant.includes(m)));
  const keptUsed = redundant.filter(m => usedInBody(m, rest));
  if (keptUsed.length) {
    log('note: keeping ' + keptUsed.length + ' reachable import(s) still referenced in the file body:');
    for (const name of keptUsed) log('  import ' + name);
    redundant = redundant.filter(m => !keptUsed.includes(m));
  }
  const seen = new Set();
  const repeated = new Set();
  for (const [name] of imports) {
    if (seen.has(name)) repeated.add(name);
    seen.add(name);
  }
  const duplicates = sorted([...repeated].filter(m => !redundant.includes(m)));

  if (!redundant.length && !duplicates.length) {
    log('imports ok: no redundant imports');
  } else {
    log('redundant imports:');
    for (const name of redundant) log('  import ' + name);
    for (const name of duplicates) log('  import ' + name + '  (duplicate)');
    if (dryRun) {
      log('dry-run: would remove ' + (redundant.length + duplicates.length) + ' import(s) from ' + rel);
    } else {
      const kept = pruneList(imports, redundant);
      write(file, render(prefix, kept, rest));
      log('removed ' + (imports.length - kept.length) + ' import(s) from ' + rel);
      await syncPrune(module, kept, redundant);
      imports = kept;
    }
  }
  if (unused) {
    if (dryRun) imports = pruneList(imports, redundant);
    await pruneUnused(file, rel, module, imports, prefix, rest, dryRun);
  }
}

const USAGE = 'usage: delete_import.mjs [-h] [--dry-run] [--unused] [--update MODULE] [--rebuild] [lean_file]';
const OPTIONS = new Map([
  ['--help', 'help'], ['--dry-run', 'dryRun'], ['--unused', 'unused'],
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
    log(USAGE + '\n\nDelete unnecessary Lemma imports from a .lean file (meta.callee in lemma table).\n\n' +
      '  lean_file       path to a .lean file\n' +
      '  -h, --help      show this help message and exit\n' +
      '  --dry-run       analyze but do not write the file\n' +
      '  --unused        also drop non-Lemma imports when lake env lean verifies removal\n' +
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

try {
  await main();
} catch (err) {
  if (!(err instanceof UsageError)) throw err;
  console.error(USAGE + '\ndelete_import.mjs: error: ' + err.message);
  process.exitCode = 2;
}

