#!/usr/bin/env node
/**
 * Print callers of a Lean file.
 *
 * Default: immediate callers, including those that other modules also call.
 * `--deep`: deepest callers, the transitive callers that no other scanned
 * module imports.
 *
 *   node scripts/blast_radius.js Lemma/Nat/Add.lean
 *   node scripts/blast_radius.js --deep Nat.Add
 *   node scripts/blast_radius.js --count Lemma/Nat/Add.lean
 *   node scripts/blast_radius.js --build Lemma/Nat/Add.lean
 *   node scripts/blast_radius.js --deep --build Lemma/Nat/Add.lean
 */
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { lakeModuleTarget as lakeTarget, moduleHeader, moduleStem } from './prune_import.js';
import { topologicalSort } from './topological_sort.js';

const ROOT = path.dirname(path.dirname(fs.realpathSync(fileURLToPath(import.meta.url))));
const LIBS = [
  'Lemma', 'Theorem', 'Def', 'Abbrev', 'Structure', 'Instance', 'Initialize',
  'Class', 'Inductive', 'Macro', 'Notation', 'Syntax',
];
const USAGE = 'Usage: node scripts/blast_radius.js [--deep] [--count] [--build] <lean-file-or-module>';

const isFile = (file) => fs.statSync(file, { throwIfNoEntry: false })?.isFile();
const relPath = (file) => path.relative(ROOT, file).split(path.sep).join('/');
const moduleOf = file => lakeTarget(relPath(file));

function parseImports(content) {
  return moduleHeader(content).imports.map(entry => entry.module);
}

function listRepoLeanFiles() {
  const listed = spawnSync(
    'git',
    ['ls-files', '-co', '--exclude-standard', '-z', '--', ...LIBS],
    { cwd: ROOT, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 },
  );
  if (listed.status !== 0) {
    throw new Error(listed.stderr.trim() || listed.error?.message || 'git ls-files failed');
  }
  const files = [];
  for (const rel of listed.stdout.split('\0')) {
    if (!rel.endsWith('.lean') || rel.endsWith('.echo.lean')) continue;
    const abs = path.join(ROOT, rel);
    if (isFile(abs)) files.push(abs);
  }
  return files;
}

function resolveInput(raw) {
  const text = String(raw ?? '').trim();
  if (!text) throw new Error(USAGE);
  if (text.endsWith('.echo.lean')) throw new Error(`skip echo sidecar: ${text}`);

  const candidates = [];
  if (text.endsWith('.lean') || text.includes('/') || text.includes('\\')) {
    candidates.push(path.isAbsolute(text) ? path.normalize(text) : path.resolve(process.cwd(), text));
    candidates.push(path.resolve(ROOT, text));
  } else if (LIBS.some((lib) => text === lib || text.startsWith(lib + '.'))) {
    candidates.push(path.join(ROOT, moduleStem(text) + '.lean'));
  } else {
    candidates.push(path.join(ROOT, 'Lemma', moduleStem(text) + '.lean'));
    candidates.push(path.join(ROOT, moduleStem(text) + '.lean'));
  }

  for (const candidate of candidates) {
    if (isFile(candidate) && candidate.endsWith('.lean') && !candidate.endsWith('.echo.lean')) {
      const rel = path.relative(ROOT, candidate);
      if (!rel.startsWith('..') && !path.isAbsolute(rel)) return candidate;
    }
  }
  throw new Error(`Lean file not found: ${text}`);
}

function addEdge(graph, from, to) {
  if (!graph.has(from)) graph.set(from, new Set());
  graph.get(from).add(to);
}

/** Reverse edges: imported module → modules that import it. */
export function buildCallerGraph(files = listRepoLeanFiles()) {
  const reverse = new Map();
  const paths = new Map(files.map((file) => [moduleOf(file), relPath(file)]));
  const modules = new Set(paths.keys());
  for (const file of files) {
    const module = moduleOf(file);
    let source;
    try {
      source = fs.readFileSync(file, 'utf8');
    } catch (error) {
      if (error.code !== 'ENOENT') throw error;
      paths.delete(module);
      modules.delete(module);
      reverse.delete(module);
      continue;
    }
    for (const imported of parseImports(source)) {
      if (!modules.has(imported)) continue;
      addEdge(reverse, imported, module);
    }
  }
  return { reverse, modules, paths };
}

export function transitiveCallers(target, reverse) {
  const callers = new Set();
  const queue = [...(reverse.get(target) ?? [])];
  for (let i = 0; i < queue.length; i++) {
    const caller = queue[i];
    if (callers.has(caller)) continue;
    callers.add(caller);
    for (const next of reverse.get(caller) ?? []) {
      if (!callers.has(next)) queue.push(next);
    }
  }
  return callers;
}

const byName = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

/** Immediate importers of the target. */
export function directCallers(target, reverse) {
  return [...(reverse.get(target) ?? [])]
    .filter((caller) => caller !== target)
    .sort(byName);
}

/** Callers that no other scanned module imports. */
export function deepestCallers(target, reverse) {
  const callers = transitiveCallers(target, reverse);
  return [...callers]
    .filter((caller) => {
      for (const next of reverse.get(caller) ?? []) {
        if (next !== caller) return false;
      }
      return true;
    })
    .sort(byName);
}

// Order direct callers through intermediate imports too. Leave cycles to
// Lake for diagnosis and keep the printed caller list unchanged.
export function buildOrder(selected, reverse) {
  return topologicalSort(selected, reverse) ?? selected;
}

export function callerFiles(input, { deep = false, build = false } = {}) {
  const file = resolveInput(input);
  const target = moduleOf(file);
  const { reverse, paths } = buildCallerGraph();
  const callers = transitiveCallers(target, reverse);
  const selected = deep ? deepestCallers(target, reverse) : directCallers(target, reverse);
  return {
    file: relPath(file),
    module: target,
    callers: callers.size,
    files: selected.map((module) => paths.get(module) ?? module),
    ...(build && !deep ? { ordered: buildOrder(selected, reverse).map(name => paths.get(name)) } : {}),
  };
}

function parseArgs(args) {
  let build = false;
  let deep = false;
  let count = false;
  let help = false;
  const positional = [];
  for (const arg of args) {
    if (arg === '--build') build = true;
    else if (arg === '--deep') deep = true;
    else if (arg === '--count') count = true;
    else if (arg === '-h' || arg === '--help') help = true;
    else if (arg.startsWith('--')) return null;
    else positional.push(arg);
  }
  if (help) return { help: true };
  if (positional.length !== 1 || !positional[0]?.trim()) return null;
  return { build, deep, count, input: positional[0] };
}


/**
 * Owner from the nearest AGENTS.md walking up from the file.
 * Agent name is the folder name, e.g. `Lemma/Tensor/**` → `Tensor`.
 */
export function ownerOf(file) {
  const abs = path.resolve(ROOT, file);
  const rootDir = path.resolve(ROOT);
  let dir = path.dirname(abs);
  while (true) {
    if (fs.existsSync(path.join(dir, 'AGENTS.md'))) {
      return path.resolve(dir) === rootDir ? 'root' : path.basename(dir);
    }
    if (path.resolve(dir) === rootDir) return 'root';
    const parent = path.dirname(dir);
    if (parent === dir) return 'root';
    dir = parent;
  }
}

const LOCK_DIR = path.join(ROOT, 'tmp', 'lean-module-locks');

function lakeBuild(file, mode) {
  const module = lakeTarget(file);
  const probe = mode !== 'wait';
  const result = withModuleLock(module, () => {
    console.error(`${probe ? 'trying ' : ''}lake build ${module}`);
    return spawnSync('lake', ['build', module], {
      cwd: ROOT,
      env: { ...process.env, LEAN_NUM_THREADS: '2',
        LEAN_BLAST_PROBE: probe ? module : '', LEAN_BLAST_LOCAL_ONLY: mode === 'local' ? '1' : '0' },
      stdio: probe ? ['inherit', 'inherit', 'inherit', 'pipe'] : 'inherit',
    });
  }, probe);
  // An Echo owner may still be preparing its build. Its dependency
  // reservations cannot be inferred from the outer module lock alone.
  if (result === null) return 'unknown';
  if (result.error) throw new Error(`could not run lake build ${module}: ${result.error.message}`);
  if (probe && result.status === 75) {
    const reply = result.output[3]?.toString();
    if (reply === 'busy\n' || reply === 'unknown\n') {
      console.error(`deferring ${module} (${reply === 'busy\n' ? 'build lock' : 'unverified dependencies'})`);
      return reply.trim();
    }
  }
  if (result.status === 0) return true;
  const owner = ownerOf(file);
  console.error(`error: lake build ${module} failed`);
  console.error(`please notify @${owner} to repair ${file}`);
  return false;
}

function withModuleLock(module, fn, probe) {
  fs.mkdirSync(LOCK_DIR, { recursive: true });
  const hash = createHash('sha256').update(module, 'utf8').digest('hex');
  // Keep the inode shared with Echo and any waiters after closing the fd.
  const fd = fs.openSync(path.join(LOCK_DIR, hash + '.lock'), 'a');
  try {
    let result = spawnSync('flock', ['-n', '-E', '75', '3'], {
      stdio: ['ignore', 'ignore', 'inherit', fd],
    });
    if (result.status === 75) {
      if (probe) return null;
      console.error(`waiting for the build lock on ${module}...`);
      result = spawnSync('flock', ['-x', '3'], {
        stdio: ['ignore', 'ignore', 'inherit', fd],
      });
    }
    if (result.error) throw result.error;
    if (result.status !== 0) throw new Error(`Cannot lock ${module}: flock exited ${result.status}`);
    return fn();
  } finally {
    fs.closeSync(fd);
  }
}

export function buildSequentially(files, run = lakeBuild) {
  const pending = [...files];
  let success = true;
  while (pending.length) {
    let completed = -1;
    for (let i = 0; pending.length > 1 && i < pending.length; i++) {
      const result = run(pending[i], i ? 'local' : 'probe');
      if (result === 'unknown') break;
      if (result !== 'busy') {
        if (!result) success = false;
        completed = i;
        break;
      }
    }
    if (completed === -1) {
      completed = 0;
      if (!run(pending[0], 'wait')) success = false;
    }
    pending.splice(completed, 1);
  }
  return success;
}

function main(args) {
  const parsed = parseArgs(args);
  if (!parsed) {
    console.error(USAGE);
    process.exitCode = 2;
    return;
  }
  if (parsed.help) {
    console.log(USAGE);
    console.log('--build builds callers sequentially, or the input if no callers are selected.');
    console.log('Busy callers may be deferred when the guard verifies local dependencies.');
    console.log('Concurrent runs and Echo share an exclusive lock per target. Different targets can build concurrently.');
    return;
  }
  const report = callerFiles(parsed.input, parsed);
  if (parsed.count) {
    console.log(report.callers);
    return;
  }
  if (parsed.deep && report.callers > 0 && report.files.length === 0) {
    console.error(`${report.file} has callers, but every caller is itself imported (cycle).`);
  }
  for (const file of report.files) console.log(file);
  if (!parsed.build) return;
  const targets = report.files.length ? report.files : [report.file];
  if (!buildSequentially(report.ordered?.length ? report.ordered : targets)) process.exitCode = 1;
}

if (process.argv[1] && pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url) {
  try {
    main(process.argv.slice(2));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
