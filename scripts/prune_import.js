#!/usr/bin/env node
/** Prune Lean imports and maintain lemma.meta.callee. */
import fs from 'node:fs';
import { createHash } from 'node:crypto';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { spawnSync } from 'node:child_process';

const ROOT = path.dirname(path.dirname(fs.realpathSync(fileURLToPath(import.meta.url))));
const normalize = name => name.replace(/^Lemma\./, '');
const read = file => fs.readFileSync(file, 'utf8').replace(/\r\n?/g, '\n');
const write = (file, text) => fs.writeFileSync(file, text, 'utf8');
// Rename over the destination so a kill leaves either the previous complete
// file or the new one, never a half-written Lean source.
function replaceFile(file, text) {
  const tmp = `${file}.${process.pid}.prune-tmp`;
  const fd = fs.openSync(tmp, 'w');
  try {
    fs.writeFileSync(fd, text);
    fs.fsyncSync(fd);
  } catch (error) {
    fs.closeSync(fd);
    fs.rmSync(tmp, { force: true });
    throw error;
  }
  fs.closeSync(fd);
  fs.renameSync(tmp, file);
}
const log = console.log;
export function lakeModuleTarget(file) {
  return file.slice(0, -5).split('/').map(part => /[.\s-]/.test(part) ? '«' + part + '»' : part).join('.');
}

export function moduleStem(name) {
  return name.replace(/«([^»/\\]+)»|\./gu, (_, part) => {
    if (part === '.' || part === '..') throw Error('Invalid module component');
    return part ?? '/';
  });
}
const source = name => path.join(ROOT, moduleStem(name) + '.lean');
const isFile = file => fs.statSync(file, { throwIfNoEntry: false })?.isFile();
let packageRoots;
// Repo files live at the root. Mathlib and the other lake packages live under
// `.lake/packages/<pkg>/<Module>.lean`.
function moduleFile(name) {
  const rel = moduleStem(name) + '.lean';
  const local = path.join(ROOT, rel);
  if (isFile(local)) return local;
  if (!packageRoots) {
    const dir = path.join(ROOT, '.lake', 'packages');
    packageRoots = fs.existsSync(dir)
      ? fs.readdirSync(dir).map(pkg => path.join(dir, pkg))
      : [];
  }
  for (const root of packageRoots) {
    const candidate = path.join(root, rel);
    if (isFile(candidate)) return candidate;
  }
  return null;
}
const sorted = values => [...values].sort((a, b) => Buffer.compare(Buffer.from(a), Buffer.from(b)));
const placeholders = values => values.map(() => '?').join(', ');
const render = (prefix, imports, rest) => prefix + imports.map(([, line]) => line).join('') + rest;

export function parseImports(content) {
  const lines = content.match(/[^\n\v\f\x1c-\x1e\x85\u2028\u2029]*(?:[\n\v\f\x1c-\x1e\x85\u2028\u2029]|$)/gu)
    .filter(Boolean);
  const entries = importEntries(content);
  let i = entries[0]?.index ?? 0;
  if (!entries.length) {
    while (i < lines.length && /^(?:module|--.*)?$/.test(lines[i].trim())) i++;
  }
  const prefix = lines.slice(0, i).join('');
  const imports = [];
  for (const entry of entries) {
    if (entry.index !== i) break;
    imports.push([entry.module, lines[i++]]);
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
    '(same fallbacks as scripts/render.js).');
}

async function getConnection() {
  if (!connection) {
    connection = await connect();
    await connection.query('SET NAMES utf8mb4');
    await connection.query('SET CHARACTER SET utf8mb4');
  }
  return connection;
}

async function sql(query, params = []) {
  const db = await getConnection();
  const [rows] = await db.execute(query, params);
  return rows;
}

function addEdge(graph, from, to) {
  if (!graph.has(from)) graph.set(from, new Set());
  graph.get(from).add(to);
}

const IMPORT_ROWS = "FROM lemma CROSS JOIN JSON_TABLE(imports, '$[*]' " +
  "COLUMNS (import VARCHAR(1024) PATH '$')) AS jt ";
const SET_CALLEE = "JSON_SET(IFNULL(meta, '{}'), '$.callee', ";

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

function findCallers(modules, graph) {
  const reverse = new Map();
  for (const [caller, imports] of graph) {
    for (const imp of imports) addEdge(reverse, imp, caller);
  }
  const callers = new Set(modules);
  const queue = [...callers];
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
  const affected = findCallers([module], graph);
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
    if (isFile(file)) for (const entry of moduleHeader(read(file)).imports) deps.push(entry.module);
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

async function syncPrune(module, imports) {
  const rows = await sql('SELECT module FROM lemma WHERE module = ?', [module]);
  if (!rows.length) {
    log('note: ' + module + ' not in lemma table; DB update skipped (scripts/run.js will insert it)');
    return false;
  }
  await sql('UPDATE lemma SET imports = ? WHERE module = ?', [JSON.stringify(imports), module]);
  return true;
}

const modulePart = /(?:[\p{L}\p{N}_'₀-₉]+|«[^»\r\n]+»)/u.source;
const moduleName = modulePart + '(?:\\.' + modulePart + ')*';
const headerToken = new RegExp(/[ \t\r\n]+|--[^\n]*|\/-|(?:module|prelude)\b|(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?/u.source + '(' + moduleName + ')', 'uy');

// Read dependencies from the header, including comments between import commands.
export function moduleHeader(text) {
  const imports = [];
  let legacy = true;
  let end = 0;
  let insertAt = 0;
  const token = headerToken;
  for (;;) {
    token.lastIndex = end;
    const match = token.exec(text);
    if (!match) break;
    const command = match[0];
    end = token.lastIndex;
    if (command === '/-') {
      let depth = 1;
      const boundary = /\/-|-\//g;
      boundary.lastIndex = end;
      while (depth) {
        const marker = boundary.exec(text);
        if (!marker) throw new Error('Unterminated comment in Lean header');
        depth += marker[0] === '/-' ? 1 : -1;
      }
      end = boundary.lastIndex;
    } else if (command === 'module') {
      legacy = false;
      insertAt = end;
    } else if (command === 'prelude') {
      insertAt = end;
    } else if (match[1]) {
      const words = command.slice(0, -match[1].length).split(/\s+/);
      imports.push({
        start: match.index,
        command,
        module: match[1],
        public: words.includes('public'),
        special: words.includes('meta') || words.includes('all'),
      });
      insertAt = end;
    }
  }
  return { imports, legacy, insertAt };
}

function insertCallerImports(text, header, rows) {
  if (!rows.length) return text;
  const newline = text.includes('\r\n') ? '\r\n' : '\n';
  const lineEnd = text.indexOf('\n', header.insertAt);
  const offset = !header.insertAt ? 0 : lineEnd < 0 ? text.length : lineEnd + 1;
  const separator = offset && text[offset - 1] !== '\n' ? newline : '';
  return text.slice(0, offset) + separator + rows.join(newline) + newline + text.slice(offset);
}

function importClosure(graph, module, publicOnly) {
  const reached = new Set([module]);
  const pending = [module];
  while (pending.length) {
    const header = graph.get(pending.pop());
    if (!header) continue;
    for (const entry of header.imports) {
      if ((publicOnly && !header.legacy && !entry.public) || reached.has(entry.module)) continue;
      reached.add(entry.module);
      pending.push(entry.module);
    }
  }
  reached.delete(module);
  return reached;
}

function checkedCommand(command, args, env = process.env) {
  const childEnv = command === 'lake' || command === 'lean'
    ? { ...env, LEAN_NUM_THREADS: '2' }
    : env;
  const result = spawnSync(command, args, { cwd: ROOT, env: childEnv, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
  if (result.error) throw result.error;
  if (result.status == null) throw new Error(command + ' terminated: ' + result.signal);
  return result;
}

function overlayBuild(build, overlay, replaced) {
  fs.mkdirSync(overlay, { recursive: true });
  for (const entry of fs.readdirSync(build, { withFileTypes: true })) {
    const from = path.join(build, entry.name);
    const to = path.join(overlay, entry.name);
    const children = replaced.filter(file => file.startsWith(entry.name + '/'));
    const isReplaced = replaced.some(file => entry.name.startsWith(file + '.'));
    if (children.length) {
      overlayBuild(from, to, children.map(file => file.slice(entry.name.length + 1)));
    } else if (!isReplaced) {
      fs.symlinkSync(from, to, entry.isDirectory() ? 'dir' : 'file');
    }
  }
}

function directCallers(module) {
  const listed = checkedCommand('git', ['grep', '--untracked', '-l', '-z', '-E',
    '-e', 'import[[:blank:]]+(all[[:blank:]]+)?' + module.replace(/[.*+?^$(){}|[\]\\]/g, '\\$&'),
    '--', '*.lean', ':(exclude)*.echo.lean']);
  if (![0, 1].includes(listed.status)) throw new Error(listed.stderr.trim());
  return listed.stdout.split('\0').filter(Boolean)
    .map(lakeModuleTarget)
    .filter(name => name !== module && isFile(source(name)) &&
      moduleHeader(read(source(name))).imports.some(entry => entry.module === module))
    .sort();
}

function planCallerFixes(module, original, current, dir, direct) {
  const headers = new Map();
  const headerFor = name => {
    if (!headers.has(name)) {
      const file = source(name);
      headers.set(name, isFile(file) ? moduleHeader(read(file)) : undefined);
    }
    return headers.get(name);
  };
  const originalHeader = moduleHeader(original);
  const prior = { get: name => name === module ? originalHeader : headerFor(name) };
  const updatedHeaders = new Map([[module, moduleHeader(current)]]);
  const graph = { get: name => updatedHeaders.get(name) ?? headerFor(name) };
  // Order direct callers only: when one imports another, compile the dependency
  // first. This DFS reads only their direct import lists, not their closures.
  const byName = new Map(direct.map(name => [name, headerFor(name)]));
  const callers = [];
  const visited = new Set();
  const visit = name => {
    if (visited.has(name)) return;
    visited.add(name);
    for (const entry of byName.get(name)?.imports ?? []) {
      if (byName.has(entry.module)) visit(entry.module);
    }
    callers.push(name);
  };
  for (const name of direct) visit(name);
  log('Direct callers: ' + (callers.join(', ') || '(none)'));
  if (!callers.length) return { edits: [], failures: [], preexisting: [] };
  const disappeared = publicOnly => {
    const remaining = importClosure(graph, module, publicOnly);
    return sorted([...importClosure(prior, module, publicOnly)].filter(name => !remaining.has(name)));
  };
  const lostDependencies = disappeared(false);
  const lostReexports = disappeared(true);
  const lost = sorted(new Set([...lostDependencies, ...lostReexports]));
  log('Lost dependencies: ' + (lostDependencies.join(', ') || '(none)'));
  log('Lost public re-exports: ' + (lostReexports.join(', ') || '(none)'));
  const affected = [module, ...callers];
  const overlay = path.join(dir, 'artifacts');
  overlayBuild(path.join(ROOT, '.lake', 'build', 'lib', 'lean'), overlay,
    affected.map(moduleStem));
  const context = checkedCommand('lake', ['env', 'printenv', 'LEAN_PATH']);
  if (context.status !== 0) throw new Error(context.stderr.trim());
  const env = { ...process.env, LEAN_PATH: overlay + path.delimiter + context.stdout.trim() };
  const prerequisiteFailures = new Map();
  const diagnostics = result => {
    const errors = result.stdout.split('\n').filter(line => /\berror(?:\([^)]*\))?:/i.test(line));
    return errors.join('\n') || (result.stderr || result.stdout).trim();
  };
  const compile = (name, text) => {
    const relative = moduleStem(name);
    const input = path.join(dir, relative + '.lean');
    const artifact = path.join(overlay, relative + '.olean');
    fs.mkdirSync(path.dirname(input), { recursive: true });
    fs.mkdirSync(path.dirname(artifact), { recursive: true });
    write(input, text);
    const args = ['-j', '2', '--root=' + dir, '-o', artifact, input];
    const attempted = new Set();
    for (;;) {
      const result = checkedCommand('lean', args, env);
      const missing = /object file '[^\n]+' of module ([\p{L}\p{N}_.'₀-₉]+) does not exist/u.exec(result.stdout)?.[1];
      if (!missing || !graph.get(missing) || affectedSet.has(missing) || attempted.has(missing)) return result;
      attempted.add(missing);
      if (prerequisiteFailures.has(missing)) return prerequisiteFailures.get(missing);
      const built = checkedCommand('lake', ['build', missing]);
      if (built.status !== 0) {
        const failure = { status: built.status, prerequisite: missing, stdout: diagnostics(built), stderr: '' };
        prerequisiteFailures.set(missing, failure);
        return failure;
      }
      const relative = moduleStem(missing);
      const buildStem = path.join(ROOT, '.lake', 'build', 'lib', 'lean', relative);
      const overlayStem = path.join(overlay, relative);
      const stem = path.basename(buildStem);
      fs.mkdirSync(path.dirname(overlayStem), { recursive: true });
      for (const entry of fs.readdirSync(path.dirname(buildStem))) {
        if (!entry.startsWith(stem + '.')) continue;
        const destination = overlayStem + entry.slice(stem.length);
        if (!fs.existsSync(destination)) {
          fs.symlinkSync(path.join(path.dirname(buildStem), entry), destination, 'file');
        }
      }
    }
  };
  const affectedSet = new Set(affected);
  const initial = compile(module, current);
  if (initial.status !== 0) throw new Error(diagnostics(initial));
  const edits = [];
  const failures = [];
  const preexisting = [];
  const recordFailure = (caller, result) => {
    const reason = result.prerequisite
      ? `could not build prerequisite ${result.prerequisite}`
      : 'could not compile with the proposed imports';
    failures.push({ caller, reason, detail: diagnostics(result) });
  };
  for (const [index, caller] of callers.entries()) {
    if (index > 0 && index % 50 === 0) log(`Verified ${index}/${callers.length} callers`);
    const file = source(caller);
    const before = fs.readFileSync(file, 'utf8');
    const baseline = compile(caller, before);
    if (baseline.status === 0) continue;
    const header = graph.get(caller);
    const { legacy, imports } = header;
    // R = oldClosure(M) − newClosure(M). Any lost module may supply a name the
    // caller can no longer see. Add only missing ones; no caller closure scan.
    // A cycle check is unnecessary here: every lost module is reachable from
    // M, and this caller directly imports M, so a path back to the caller
    // would already have been an import cycle before pruning.
    const outer = imports.find(entry => entry.module === module);
    const rows = (outer?.public && !legacy ? 'public import ' : 'import ');
    let additions = lost.flatMap(dependency => {
      if (caller === dependency) return [];
      if (imports.some(entry => entry.module === dependency)) return [];
      return [rows + dependency];
    });
    const inject = rowsToAdd => insertCallerImports(before, header, rowsToAdd);
    const seeded = additions.length ? compile(caller, inject(additions)) : baseline;
    if (seeded.status !== 0) {
      // Classify only after the cheap repair attempt: if the untouched caller
      // does not build against the original module, this is a predate issue.
      const originalBuild = checkedCommand('lake', ['build', caller]);
      if (originalBuild.status !== 0) {
        preexisting.push({ caller, detail: diagnostics(originalBuild) });
        continue;
      }
      recordFailure(caller, seeded);
      continue;
    }
    // Limit minimization to additions. Existing caller imports stay in place.
    for (let i = 0; i < additions.length;) {
      const trial = additions.filter((_, index) => index !== i);
      if (compile(caller, inject(trial)).status === 0) {
        additions = trial;
        i = 0;
      } else i++;
    }
    const after = inject(additions);
    const final = compile(caller, after);
    if (final.status !== 0) {
      recordFailure(caller, final);
      // A successful trial may have emitted artifacts earlier. Do not let a
      // downstream check use those artifacts for a caller whose edits failed.
      const stem = path.join(overlay, moduleStem(caller));
      for (const suffix of ['.olean', '.olean.private', '.olean.server', '.ir']) {
        fs.rmSync(stem + suffix, { force: true });
      }
      continue;
    }
    updatedHeaders.set(caller, moduleHeader(after));
    edits.push({ file, before, after });
    log(caller + ': add ' + additions.join(', '));
  }
  log('Callers needing import changes: ' + edits.length);
  return { edits, failures, preexisting };
}

// Include imports separated by header comments, even across multiple blocks.
function headerImports(content) {
  const header = moduleHeader(content);
  return { imports: header.imports.map(e => [e.module, e.command]), isModule: !header.legacy };
}

const MATHLIB_PACKAGE = path.join(ROOT, '.lake', 'packages', 'mathlib') + path.sep;

function inMathlibPackage(file) {
  return !!file && file.startsWith(MATHLIB_PACKAGE);
}

// Replace an umbrella with the modules it re-exports. A `public meta import`
// still re-exports its public names, so it is a candidate; a private `meta
// import` is not. The caller keeps a candidate only when the file still
// compiles, which drops a sibling such as `Theorem.Lean.Meta.Expr` that does
// not provide the names the file needs.
//
// `--prune-mathlib` opens modules in the mathlib package. Without it, a
// `Mathlib.*` import is a leaf. Even with the flag, stop at
// `Mathlib.Data.Nat.Init`: its child `Mathlib.Data.Nat.Notation` is enough for
// `ℕ`, and opening that module is the extra compile.
function narrowerImports(candidate, line, { pruneMathlib = false } = {}) {
  const file = moduleFile(candidate);
  if (!file) return [];
  if (inMathlibPackage(file) && !pruneMathlib) return [];
  // `ℕ` is introduced by Notation, which Init already imports. Do not open Init.
  if (candidate === 'Mathlib.Data.Nat.Init') return [];
  const { imports, isModule } = headerImports(read(file));
  // Expansion cannot preserve the extra visibility of an import all command.
  if (imports.some(([, command]) => /\bimport[ \t]+all[ \t]+/.test(command))) return [];
  const modifiers = line.slice(0, line.indexOf('import'));
  if (/\bmeta\b/.test(modifiers) && !/\bpublic\b/.test(modifiers)) return [];
  const publicOnly = /\bpublic\b/.test(modifiers) && isModule;
  return imports
    .filter(([, childLine]) => {
      const isPublic = /^\s*public\b/.test(childLine);
      const meta = /\bmeta\b/.test(childLine);
      if (meta && !isPublic) return false;
      if (publicOnly && !isPublic) return false;
      return true;
    })
    .map(([child]) => child === 'Mathlib.Data.Nat.Notation' ? 'Mathlib.Data.Nat.Init' : child);
}

const importLine = new RegExp(/^(\s*)((?:(?:public|meta)[ \t]+)*import)[ \t]+/u.source +
  '(' + moduleName + ')' + /(?:[ \t]*--.*)?[ \t]*\r?$/u.source, 'u');

export function importEntries(source, header = moduleHeader(source)) {
  // Only whole-line commands are safe to replace. Keep original offsets and
  // line endings even when nested header comments contain import examples.
  const entries = [];
  let index = 0, start = 0;
  for (const entry of header.imports) {
    while (start < entry.start) {
      const next = source.indexOf('\n', start);
      if (next < 0 || next >= entry.start) break;
      start = next + 1;
      index++;
    }
    const end = source.indexOf('\n', entry.start);
    const line = source.slice(start, end < 0 ? source.length : end);
    const match = importLine.exec(line);
    if (match && match[3] === entry.module)
      entries.push({ index, prefix: match[2], module: match[3], line });
  }
  return entries;
}

/** Stable identity of one import statement, ignoring indentation and a trailing comment. */
export function importKey(entry) {
  return `${entry.prefix} ${entry.module}`;
}

/**
 * The crack-down algorithm is greedy import minimization with dependency
 * expansion. It tries deleting an import first. If deletion fails, it tries
 * each direct public dependency alone, including a `public meta import`, and
 * keeps the first one that still compiles. That is the least module at this
 * step. The whole child list is only used when no single child compiles.
 *
 * An import that has already been tried is skipped. `processed` is that set of
 * `importKey` values; the caller persists it so the next run does not compile
 * the same statement again. `onAccept` runs after each edit that compiles, with
 * the source to publish. `onSettled` runs when a statement cannot be pruned.
 */
export function minimizeImports(source, accepts, {
  dependencies = () => [],
  keep = () => false,
  processed = null,
  onAccept = null,
  onSettled = null,
  tryGroups = false,
} = {}) {
  const done = processed instanceof Set ? processed : null;
  // Stateless moves can discard redundant imports together before the usual
  // fixed-point pass. Keep the trial count bounded even if every import matters.
  const deletionsFirst = tryGroups && !done && !onAccept;
  if (deletionsFirst) {
    const candidates = importEntries(source).filter(entry => !keep(entry));
    if (candidates.length >= 6) {
      const mid = Math.ceil(candidates.length / 2);
      for (const group of [candidates, candidates.slice(0, mid), candidates.slice(mid)]) {
        const indices = new Set(group.map(entry => entry.index));
        const trial = source.split("\n").filter((_, i) => !indices.has(i)).join("\n");
        if (accepts(trial)) {
          source = trial;
          break;
        }
      }
    }
  }
  const settle = entry => {
    if (!done) return;
    const key = importKey(entry);
    if (done.has(key)) return;
    done.add(key);
    onSettled?.(key);
  };
  for (;;) {
    const imports = importEntries(source);
    // Finish cheap deletions before trying any umbrella's children. A later
    // deletion can make an earlier trial succeed, so repeat to a fixed point.
    // An accepted expansion below also restarts this pass.
    if (deletionsFirst) {
      const lines = source.split("\n");
      let removed = 0;
      for (const entry of imports) {
        if (keep(entry)) continue;
        const index = entry.index - removed;
        const [line] = lines.splice(index, 1);
        const trial = lines.join("\n");
        if (accepts(trial)) {
          source = trial;
          removed++;
        } else {
          lines.splice(index, 0, line);
        }
      }
      if (removed) continue;
    }
    let changed = false;
    for (const entry of imports) {
      if (keep(entry)) continue;
      if (done?.has(importKey(entry))) continue;
      const replace = modules => {
        const lines = source.split("\n");
        lines.splice(entry.index, 1, ...modules.map(module => `${entry.prefix} ${module}`));
        const trial = lines.join("\n");
        if (!accepts(trial)) return false;
        source = trial;
        onAccept?.(source, entry);
        return true;
      };
      if (!deletionsFirst && replace([])) {
        changed = true;
        break;
      }
      const deps = dependencies(entry);
      if (!deps?.length || deps.includes(entry.module)) {
        settle(entry);
        continue;
      }
      const duplicates = new Set(imports.filter(other => other.prefix === entry.prefix).map(other => other.module));
      const replacement = [...new Set(deps)].filter(module => !duplicates.has(module));
      if (!replacement.length) {
        settle(entry);
        continue;
      }
      let narrowed = false;
      for (const module of replacement) {
        if (replace([module])) {
          narrowed = true;
          break;
        }
      }
      if (!narrowed && replacement.length > 1) narrowed = replace(replacement);
      if (narrowed) {
        changed = true;
        break;
      }
      settle(entry);
    }
    if (!changed) return source;
  }
}

/**
 * Compile-verified `minimizeImports` for standalone module text. A candidate is
 * accepted only when `lake env lean` elaborates the temporary probe. If the
 * baseline itself fails to elaborate, no import is removed and `verified` is
 * false so callers can retain the original header.
 */
export function minimizeImportsCompiled(source, {
  module = null,
  dependencies = null,
  keep = () => false,
  pruneMathlib = false,
  probeName = "Probe.lean",
} = {}) {
  if (!importEntries(source).length) {
    return { source, pruned: false, verified: true, removed: [] };
  }
  const tmp = path.join(ROOT, "tmp");
  fs.mkdirSync(tmp, { recursive: true });
  const dir = fs.mkdtempSync(path.join(tmp, "prune_import_compiled_"));
  // Attributes such as @[path] derive the exported name from the module.
  // Mirror its path under a temporary Lean root, including during previews.
  const probe = module && !/[\\/]/.test(module) && module.split('.').every(Boolean)
    ? path.join(dir, ...module.split('.')) + '.lean'
    : path.join(dir, path.basename(probeName));
  const checked = new Map();
  const compiles = body => {
    if (checked.has(body)) return checked.get(body);
    write(probe, body);
    const result = spawnSync("lake", ["env", "lean", "-j", "2", "--root=" + dir, probe], {
      cwd: ROOT, env: { ...process.env, LEAN_NUM_THREADS: '2' }, encoding: "utf8", maxBuffer: 20 * 1024 * 1024,
    });
    if (result.error || result.signal || result.status == null) {
      throw new Error(result.error?.message ?? `Lean terminated: ${result.signal}`);
    }
    const ok = result.status === 0;
    checked.set(body, ok);
    return ok;
  };
  try {
    fs.mkdirSync(path.dirname(probe), { recursive: true });
    if (!compiles(source)) {
      return { source, pruned: false, verified: false, removed: [] };
    }
    const resolveDependencies = dependencies ?? (entry => {
      const children = narrowerImports(entry.module, entry.line, { pruneMathlib });
      if (!module) return children;
      return children.some(child => {
        const closure = fileClosure(child);
        return child === module || closure.has(module) || closure.has(entry.module);
      }) ? [] : children;
    });
    const minimized = minimizeImports(source, compiles, {
      dependencies: resolveDependencies,
      keep,
    });
    const before = new Set(importEntries(source).map(entry => entry.module));
    const after = new Set(importEntries(minimized).map(entry => entry.module));
    const removed = [...before].filter(module => !after.has(module));
    return { source: minimized, pruned: minimized !== source, verified: true, removed };
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function progressPath(rel) {
  return path.join(ROOT, 'tmp', 'prune_progress', rel.replaceAll('/', '__') + '.json');
}

function readProgress(rel) {
  const file = progressPath(rel);
  if (!isFile(file)) return null;
  try {
    const data = JSON.parse(fs.readFileSync(file, 'utf8'));
    if (data?.rel !== rel || typeof data.baseline !== 'string' || typeof data.written !== 'string' || !Array.isArray(data.processed)) {
      return null;
    }
    return data;
  } catch {
    return null;
  }
}

function writeProgress(data) {
  const file = progressPath(data.rel);
  fs.mkdirSync(path.dirname(file), { recursive: true });
  const tmp = file + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(data));
  fs.renameSync(tmp, file);
}

async function pruneUnused(file, rel, module, imports, prefix, rest, { dryRun, pruneMathlib = false }, direct) {
  if (!imports.length) return;
  const originalFile = fs.readFileSync(file, 'utf8');
  const original = render(prefix, imports, rest);
  if (originalFile.replace(/\r\n?/g, '\n') !== original) {
    throw new Error('File changed before import verification: ' + file);
  }
  let current;
  let callers = { edits: [], failures: [], preexisting: [] };
  const tmp = path.join(ROOT, 'tmp');
  fs.mkdirSync(tmp, { recursive: true });
  const dir = fs.mkdtempSync(path.join(tmp, 'prune_import_'));
  const probe = path.join(dir, path.basename(file));
  const checked = new Map();
  const compiles = body => {
    if (checked.has(body)) return checked.get(body);
    write(probe, body);
    const result = spawnSync('lake', ['env', 'lean', '-j', '2', probe], {
      cwd: ROOT, env: { ...process.env, LEAN_NUM_THREADS: '2' }, encoding: 'utf8', maxBuffer: 20 * 1024 * 1024,
    });
    if (result.error || result.signal || result.status == null) {
      throw new Error(result.error?.message ?? `Lean terminated: ${result.signal}`);
    }
    const ok = result.status === 0;
    checked.set(body, ok);
    return ok;
  };
  const crlf = originalFile.includes('\r\n');
  const toDisk = text => crlf ? text.replaceAll('\n', '\r\n') : text;
  const snapshots = new Map([[file, originalFile]]);
  const checkSnapshots = () => {
    for (const [f, expected] of snapshots) {
      if (fs.readFileSync(f, 'utf8') !== expected) throw new Error('File changed during import verification: ' + f);
    }
  };
  const saved = dryRun ? null : readProgress(rel);
  const resume = saved?.written === original;
  const baseline = resume ? saved.baseline : original;
  const processed = new Set(resume ? saved.processed : []);
  const progress = () => ({ rel, baseline, written: current ?? original, processed: [...processed] });
  const publish = next => {
    if (dryRun) return;
    checkSnapshots();
    replaceFile(file, toDisk(next));
    snapshots.set(file, toDisk(next));
    current = next;
    writeProgress(progress());
    log(`saved ${rel}`);
  };
  try {
    for (const caller of direct.map(source)) snapshots.set(caller, fs.readFileSync(caller, 'utf8'));
    if (!dryRun && !resume) writeProgress(progress());
    if (resume) log(`resuming ${rel}: skipping ${processed.size} processed import(s)`);
    if (!compiles(original)) throw new Error(`Original file failed the Lean probe: ${rel}`);
    current = minimizeImports(original, compiles, {
      processed,
      onAccept: publish,
      onSettled: key => {
        if (dryRun) return;
        writeProgress(progress());
        log(`settled ${key}`);
      },
      dependencies: entry => {
        const children = narrowerImports(entry.module, entry.line, { pruneMathlib });
        return children.some(child => child === module ||
          fileClosure(child).has(entry.module)) ? [] : children;
      },
    });
    if (current !== baseline) {
      checkSnapshots();
      callers = planCallerFixes(module, baseline, current, dir, direct);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }

  if (callers.preexisting.length) {
    console.error(`Callers already failing before pruning (${callers.preexisting.length}; left untouched):`);
    for (const { caller, detail } of callers.preexisting) {
      console.error(`  ${caller}\n${detail}`);
    }
  }
  if (callers.failures.length) {
    console.error(`Unverified callers (${callers.failures.length}):`);
    for (const { caller, reason, detail } of callers.failures) {
      console.error(`  ${caller}: ${reason}\n${detail}`);
    }
    process.exitCode = 1;
  }
  if (current === baseline) {
    log('unused imports: no supported import changes');
  } else if (dryRun) {
    log(`dry-run: final imports for ${rel}\n${importEntries(current).map(entry => entry.line.trim()).join('\n')}`);
  } else if (callers.failures.length) {
    log(`target file already saved; ${callers.failures.length} direct caller(s) could not be repaired`);
  } else {
    const after = toDisk(current);
    const diskNow = snapshots.get(file);
    const edits = [
      ...(diskNow === after ? [] : [{ file, before: diskNow, after }]),
      ...callers.edits,
    ];
    const written = [];
    const lemmaEdits = [{ file, after }, ...callers.edits]
      .filter(edit => path.relative(ROOT, edit.file).startsWith('Lemma' + path.sep));
    if (JSON.stringify(directCallers(module)) !== JSON.stringify(direct))
      throw new Error('Direct callers changed during verification. Rerun pruning for ' + rel);
    const db = lemmaEdits.length ? await getConnection() : null;
    // Disjoint direct callers can still share transitive metadata. Serialize
    // the graph snapshot and its updates after all probes and caller scans.
    const metadata = db ? acquirePruneLock('metadata.lock', 'lemma metadata') : null;
    let begun = false;
    try {
      if (db) {
        await db.beginTransaction();
        begun = true;
      }
      const changed = [];
      for (const { file: lemmaFile, after: lemmaSource } of lemmaEdits) {
        const name = normalize(path.relative(ROOT, lemmaFile).slice(0, -5).split(path.sep).join('.'));
        const imports = moduleHeader(lemmaSource).imports.map(entry => entry.module);
        if (await syncPrune(name, imports)) changed.push(name);
      }
      if (changed.length) {
        const graph = await loadGraph();
        const affected = findCallers(changed, graph);
        await updateMeta(affected, graph, computeReach(graph, affected));
      }
      checkSnapshots();
      for (const edit of edits) {
        if (fs.readFileSync(edit.file, 'utf8') !== edit.before) {
          throw new Error('File changed during import verification: ' + edit.file);
        }
        replaceFile(edit.file, edit.after);
        written.push(edit);
      }
      await db?.commit();
    } catch (error) {
      try {
        if (begun) await db.rollback();
      } finally {
        for (const edit of written.reverse()) {
          if (isFile(edit.file) && fs.readFileSync(edit.file, 'utf8') === edit.after)
            replaceFile(edit.file, edit.before);
          else console.error('Rollback skipped externally changed file: ' + edit.file);
        }
      }
      throw error;
    } finally {
      if (metadata !== null) fs.closeSync(metadata);
    }
    if (lemmaEdits.length) log('Synced imports and caller metadata for changed Lemma files');
    log(`updated imports in ${rel}`);
  }
}

async function processFile(file, options) {
  const relative = path.relative(ROOT, file);
  if (relative === '..' || relative.startsWith('..' + path.sep) || path.isAbsolute(relative)) {
    throw new Error(file + ' is outside the repository');
  }
  const rel = relative.split(path.sep).join('/');
  if (!rel.endsWith('.lean')) throw new UsageError('expected a .lean file: ' + rel);
  const module = lakeModuleTarget(rel);
  fs.mkdirSync(lockDir, { recursive: true });
  for (;;) {
    const direct = directCallers(module);
    // Even an unchanged caller can depend on two targets re-exporting the same import.
    const paths = new Set([file, ...direct.map(name => fs.realpathSync(source(name)))]);
    const held = [];
    try {
      for (const target of [...paths].sort()) {
        const key = createHash('sha256').update(target).digest('hex');
        held.push(acquirePruneLock(key, path.relative(ROOT, target)));
      }
      if (JSON.stringify(directCallers(module)) !== JSON.stringify(direct)) continue;
      const { imports, prefix, rest } = parseImports(read(file));
      return await pruneUnused(file, rel, module, imports, prefix, rest, options, direct);
    } finally {
      for (const fd of held.reverse()) fs.closeSync(fd);
    }
  }
}

const USAGE = 'usage: prune_import.js [-h] [--dry-run] [--prune-mathlib] [--update MODULE] [--rebuild] [lean_file]';

// Keep stable lock inodes across atomic source replacements and waiting jobs.
const lockDir = path.join(ROOT, 'tmp', 'prune_import_locks');
function acquirePruneLock(key, target) {
  const fd = fs.openSync(path.join(lockDir, key), 'a');
  try {
    let result = spawnSync('flock', ['-n', '-E', '75', '3'], {
      stdio: ['ignore', 'ignore', 'ignore', fd],
    });
    if (result.status === 75) {
      console.error('prune_import.js: waiting for lock on ' + target);
      result = spawnSync('flock', ['-x', '3'], {
        stdio: ['ignore', 'ignore', 'ignore', fd],
      });
    }
    if (result.error) throw result.error;
    if (result.status !== 0) throw new Error(`Cannot lock ${target}: flock exited ${result.status}`);
    return fd;
  } catch (error) {
    fs.closeSync(fd);
    throw error;
  }
}
const OPTIONS = new Map([
  ['--help', 'help'], ['--dry-run', 'dryRun'], ['--prune-mathlib', 'pruneMathlib'],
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
    log(USAGE + '\n\nPrune imports and apply verified repairs to direct callers. Exit 1 if any direct caller cannot be verified.\n' +
      'A sound prune is written to the Lean file immediately. An import already tried is skipped on the next pass and the next run (tmp/prune_progress). A killed process keeps that half-done file.\n\n' +
      '  lean_file       path to a .lean file\n' +
      '  -h, --help      show this help message and exit\n' +
      '  --dry-run       analyze but do not write the file\n' +
      '  --prune-mathlib narrow imports inside the mathlib package, stopping at\n' +
      '                  Mathlib.Data.Nat.Init. Without this flag a Mathlib.* import is kept as-is\n' +
      '  --update MODULE incrementally update meta.callee for a changed module and its callers\n' +
      '  --rebuild       recompute meta.callee for every module from current direct imports\n\n' +
      'Jobs lock the target and all direct callers in sorted path order. Disjoint jobs probe concurrently.\n' +
      'Only the final lemma metadata transaction uses a shared lock.');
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
    if (err instanceof UsageError) {
      console.error(USAGE + '\nprune_import.js: error: ' + err.message);
      process.exitCode = 2;
    } else {
      throw err;
    }
  }
}

