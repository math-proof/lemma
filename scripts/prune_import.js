#!/usr/bin/env node
/** Prune Lean imports and maintain lemma.meta.callee. */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { spawnSync } from 'node:child_process';

const ROOT = path.dirname(path.dirname(fs.realpathSync(fileURLToPath(import.meta.url))));
const normalize = name => name.replace(/^Lemma\./, '');
const read = file => fs.readFileSync(file, 'utf8').replace(/\r\n?/g, '\n');
const write = (file, text) => fs.writeFileSync(file, text, 'utf8');
const log = console.log;
const IMPORT = /^(?:(?:public|meta)\s+)*import\s+([\p{L}\p{N}_.']+)\s*$/u;
const source = name => path.join(ROOT, name.replaceAll('.', '/') + '.lean');
const isFile = file => fs.statSync(file, { throwIfNoEntry: false })?.isFile();
const sorted = values => [...values].sort((a, b) => Buffer.compare(Buffer.from(a), Buffer.from(b)));
const placeholders = values => values.map(() => '?').join(', ');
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
    '(same fallbacks as scripts/echo.js).');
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

async function syncPrune(module, imports) {
  const rows = await sql('SELECT module FROM lemma WHERE module = ?', [module]);
  if (!rows.length) {
    log('note: ' + module + ' not in lemma table; DB update skipped (scripts/run.js will insert it)');
    return false;
  }
  await sql('UPDATE lemma SET imports = ? WHERE module = ?', [JSON.stringify(imports), module]);
  return true;
}

// Read dependencies from the header, including comments between import commands.
function moduleHeader(text) {
  const imports = [];
  let legacy = true;
  let end = 0;
  const token = /[ \t\r\n]+|--[^\n]*|\/-|(?:module|prelude)\b|(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?[\p{L}\p{N}_.'₀-₉]+/uy;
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
    } else if (!command.startsWith('--') && /\bimport\b/.test(command)) {
      const words = command.split(/\s+/);
      imports.push({ module: words.at(-1), public: words.includes('public') });
    }
  }
  return { imports, legacy, end };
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

function callerOrder(graph, module) {
  const reverse = new Map();
  for (const [caller, header] of graph) {
    for (const entry of header.imports) addEdge(reverse, entry.module, caller);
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
  const order = [];
  const visited = new Set();
  const visit = caller => {
    if (visited.has(caller)) return;
    visited.add(caller);
    for (const entry of graph.get(caller).imports) {
      if (callers.has(entry.module)) visit(entry.module);
    }
    order.push(caller);
  };
  for (const caller of callers) visit(caller);
  return order;
}

function checkedCommand(command, args, env = process.env) {
  const result = spawnSync(command, args, { cwd: ROOT, env, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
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

function planCallerFixes(module, original, current, dir) {
  const listed = checkedCommand('git', ['ls-files', '-z', '--cached', '--others', '--exclude-standard',
    '--', '*.lean', ':(exclude)*.echo.lean']);
  if (listed.status !== 0) throw new Error(listed.stderr.trim());
  const graph = new Map();
  for (const file of new Set(listed.stdout.split('\0').filter(Boolean))) {
    const abs = path.join(ROOT, file);
    if (!isFile(abs)) continue;
    graph.set(file.slice(0, -5).replaceAll('/', '.'), moduleHeader(fs.readFileSync(abs, 'utf8')));
  }
  graph.set(module, moduleHeader(original));
  const downstream = callerOrder(graph, module);
  const prior = new Map(graph);
  graph.set(module, moduleHeader(current));
  const disappeared = publicOnly => {
    const remaining = importClosure(graph, module, publicOnly);
    return sorted([...importClosure(prior, module, publicOnly)].filter(name => !remaining.has(name)));
  };
  const lostDependencies = disappeared(false);
  const lostReexports = disappeared(true);
  const lost = [...new Set([...lostDependencies, ...lostReexports])]
    .map(name => ({ name, breadth: importClosure(prior, name, false).size }))
    .sort((a, b) => b.breadth - a.breadth)
    .map(({ name }) => name);
  log('Lost dependencies: ' + (lostDependencies.join(', ') || '(none)'));
  log('Lost public re-exports: ' + (lostReexports.join(', ') || '(none)'));
  // Propagate sets of lost modules through the graph in dependency order. A
  // caller that still receives them through other imports needs no Lean probe.
  const lostSet = new Set(lost);
  const reachLost = (headers, publicOnly) => {
    const cache = new Map();
    const from = (name, includePrivateDirect = false) => {
      if (!includePrivateDirect && cache.has(name)) return cache.get(name);
      const reached = new Set(lostSet.has(name) ? [name] : []);
      if (!includePrivateDirect) cache.set(name, reached);
      const header = headers.get(name);
      for (const entry of header?.imports ?? []) {
        if (publicOnly && !includePrivateDirect && !header.legacy && !entry.public) continue;
        for (const dependency of from(entry.module)) reached.add(dependency);
      }
      return reached;
    };
    return from;
  };
  const reach = [false, true].map(publicOnly => [reachLost(prior, publicOnly), reachLost(graph, publicOnly)]);
  const callers = lost.length ? downstream.filter(caller => reach.some(([before, after]) =>
    [false, true].some(direct => {
      const remaining = after(caller, direct);
      return [...before(caller, direct)].some(dependency => !remaining.has(dependency));
    }))) : [];
  log('Downstream importers: ' + downstream.length);
  log('Candidate callers: ' + callers.length + (callers.length && callers.length <= 12 ? ' (' + callers.join(', ') + ')' : ''));
  if (!callers.length) return { edits: [], failures: [] };

  const affected = [module, ...callers];
  const overlay = path.join(dir, 'artifacts');
  overlayBuild(path.join(ROOT, '.lake', 'build', 'lib', 'lean'), overlay,
    affected.map(name => name.replaceAll('.', '/')));
  const context = checkedCommand('lake', ['env', 'printenv', 'LEAN_PATH']);
  if (context.status !== 0) throw new Error(context.stderr.trim());
  const env = { ...process.env, LEAN_PATH: overlay + path.delimiter + context.stdout.trim() };
  const prerequisiteFailures = new Map();
  const diagnostics = result => {
    const errors = result.stdout.split('\n').filter(line => /\berror(?:\([^)]*\))?:/i.test(line));
    return errors.join('\n') || (result.stderr || result.stdout).trim();
  };
  const compile = (name, text) => {
    const relative = name.replaceAll('.', '/');
    const input = path.join(dir, relative + '.lean');
    const artifact = path.join(overlay, relative + '.olean');
    fs.mkdirSync(path.dirname(input), { recursive: true });
    fs.mkdirSync(path.dirname(artifact), { recursive: true });
    write(input, text);
    const args = ['--root=' + dir, '-o', artifact, input];
    const attempted = new Set();
    for (;;) {
      const result = checkedCommand('lean', args, env);
      const missing = /object file '[^\n]+' of module ([\p{L}\p{N}_.'₀-₉]+) does not exist/u.exec(result.stdout)?.[1];
      if (!missing || !graph.has(missing) || affectedSet.has(missing) || attempted.has(missing)) return result;
      attempted.add(missing);
      if (prerequisiteFailures.has(missing)) return prerequisiteFailures.get(missing);
      const built = checkedCommand('lake', ['build', missing]);
      if (built.status !== 0) {
        const failure = { status: built.status, prerequisite: missing, stdout: diagnostics(built), stderr: '' };
        prerequisiteFailures.set(missing, failure);
        return failure;
      }
      const relative = missing.replaceAll('.', '/');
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
    if (baseline.prerequisite) {
      recordFailure(caller, baseline);
      continue;
    }
    const previousPublic = importClosure(prior, caller, true);
    const previous = importClosure(prior, caller, false);
    const publicNow = importClosure(graph, caller, true);
    const { end, legacy, imports } = graph.get(caller);
    const earlier = before.slice(0, end).trimEnd();
    const later = before.slice(earlier.length);
    let additions = lost.flatMap(dependency => {
      if (!previous.has(dependency) || caller === dependency ||
          importClosure(graph, dependency, false).has(caller)) return [];
      const reexport = previousPublic.has(dependency) && !publicNow.has(dependency);
      if (imports.some(entry => entry.module === dependency && (!reexport || entry.public))) return [];
      return [(reexport && !legacy ? 'public import ' : 'import ') + dependency];
    });
    const newline = before.includes('\r\n') ? '\r\n' : '\n';
    const inject = rows => rows.length ? earlier + newline + rows.join(newline) + later : before;
    const seeded = additions.length ? compile(caller, inject(additions)) : baseline;
    if (seeded.status !== 0) {
      recordFailure(caller, seeded);
      continue;
    }
    // Minimize just the new imports. Each accepted trial leaves the artifact
    // usable for the next caller, and the final compile restores it after failures.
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
      const stem = path.join(overlay, caller.replaceAll('.', '/'));
      for (const suffix of ['.olean', '.olean.private', '.olean.server', '.ir']) {
        fs.rmSync(stem + suffix, { force: true });
      }
      continue;
    }
    graph.set(caller, moduleHeader(after));
    edits.push({ file, before, after });
    log(caller + ': add ' + additions.join(', '));
  }
  log('Callers needing import changes: ' + edits.length);
  return { edits, failures };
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

async function pruneUnused(file, rel, module, imports, prefix, rest, { dryRun }) {
  if (!imports.length) return;
  const originalFile = fs.readFileSync(file, 'utf8');
  const original = render(prefix, imports, rest);
  if (originalFile.replace(/\r\n?/g, '\n') !== original) {
    throw new Error('File changed before import verification: ' + file);
  }
  let current;
  let callers = { edits: [], failures: [] };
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
        return children.some(child => child === module ||
          fileClosure(child).has(entry.module)) ? [] : children;
      },
    });
    if (current !== original) callers = planCallerFixes(module, original, current, dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }

  if (callers.failures.length) {
    console.error(`Unverified callers (${callers.failures.length}):`);
    for (const { caller, reason, detail } of callers.failures) {
      console.error(`  ${caller}: ${reason}\n${detail}`);
    }
    process.exitCode = 1;
  }
  if (current === original) {
    log('unused imports: no supported import changes');
  } else if (dryRun) {
    log(`dry-run: final imports for ${rel}\n${importEntries(current).map(entry => entry.line.trim()).join('\n')}`);
  } else {
    const after = originalFile.includes('\r\n') ? current.replaceAll('\n', '\r\n') : current;
    const edits = [{ file, before: originalFile, after }, ...callers.edits];
    const written = [];
    const lemmaEdits = edits.filter(edit => path.relative(ROOT, edit.file).startsWith('Lemma' + path.sep));
    const db = lemmaEdits.length ? await getConnection() : null;
    await db?.beginTransaction();
    try {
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
      for (const edit of edits) {
        if (fs.readFileSync(edit.file, 'utf8') !== edit.before) {
          throw new Error('File changed during import verification: ' + edit.file);
        }
        written.push(edit);
        write(edit.file, edit.after);
      }
      await db?.commit();
    } catch (error) {
      try {
        await db?.rollback();
      } finally {
        for (const edit of written.reverse()) write(edit.file, edit.before);
      }
      throw error;
    }
    if (lemmaEdits.length) log('Synced imports and caller metadata for changed Lemma files');
    log(`updated imports in ${rel}`);
  }
}

async function processFile(file, options) {
  const content = read(file);
  const relative = path.relative(ROOT, file);
  if (relative === '..' || relative.startsWith('..' + path.sep) || path.isAbsolute(relative)) {
    throw new Error(file + ' is outside the repository');
  }
  const rel = relative.split(path.sep).join('/');
  if (!rel.endsWith('.lean')) throw new UsageError('expected a .lean file: ' + rel);
  const module = rel.slice(0, -'.lean'.length).replaceAll('/', '.');
  const { imports, prefix, rest } = parseImports(content);
  await pruneUnused(file, rel, module, imports, prefix, rest, options);
}

const USAGE = 'usage: prune_import.js [-h] [--dry-run] [--update MODULE] [--rebuild] [lean_file]';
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
    log(USAGE + '\n\nPrune imports and apply verified caller repairs. Exit 1 if any caller cannot be verified.\n\n' +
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
    console.error(USAGE + '\nprune_import.js: error: ' + err.message);
    process.exitCode = 2;
  }
}

