// Linux memory budgets: a systemd user slice on v2 or the WSL v1 group.
import fs from 'node:fs';
import { createHash } from 'node:crypto';
import path from 'node:path';
import { homedir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { spawn, spawnSync } from 'node:child_process';
import { once } from 'node:events';
import { setTimeout as delay } from 'node:timers/promises';

const slice = 'leanbuild.slice';
const unit = path.join(process.env.XDG_CONFIG_HOME || path.join(homedir(), '.config'), 'systemd/user', slice);
const v2 = fs.existsSync(unit) && fs.existsSync('/sys/fs/cgroup/cgroup.controllers') &&
  fs.readFileSync(unit, 'utf8').startsWith('# Managed by scripts/installLeanBudget.sh\n');
let group = '/sys/fs/cgroup/memory/lean-build';
const state = v2 ? path.join(process.env.XDG_RUNTIME_DIR || '/run/user/' + process.getuid(), 'lean-build-paused') : '/run/lean-budget/paused';

function selectSlice() {
  const result = spawnSync('systemctl', ['--user','show','--property=ControlGroup','--value',slice], {encoding:'utf8'});
  const name = result.stdout?.trim();
  if (result.status !== 0 || !name?.startsWith('/') || !name.endsWith('/' + slice))
    throw Error('Lean user slice unavailable. Run bash scripts/installLeanBudget.sh in the user session.');
  group = '/sys/fs/cgroup' + name;
}
const launcher = fileURLToPath(import.meta.url);
const GiB = 2 ** 30;
const pauseGiB = 16;
const resumeGiB = 14;
const log = path.resolve(path.dirname(launcher), '../tmp/lean-build-guard.log');
// Separate from the outer Echo/blast_radius locks: those callers already
// hold their own module locks while invoking Lake.
const lakeLockDir = path.join(path.dirname(log), 'lake-build-locks');

function event(type, pid, { file, label }, detail) {
  const record = { timestamp: new Date().toISOString(), event: type, pid, file, ...detail };
  fs.appendFileSync(log, JSON.stringify(record) + '\n', { mode: 0o600 });
  if (type === 'queue' || type === 'resume') {
    const usage = detail.effective == null ? '' : ` (memory: ${(detail.effective / GiB).toFixed(2)} GiB)`;
    const target = label !== file && detail.key?.startsWith('target:') ? detail.key.slice(7) : '';
    const blocker = target.length > 100 ? target.slice(0, 48) + '…' + target.slice(-48) : target;
    const progress = detail.ready ? `, starting ${detail.ready} now` : '';
    console.error(`[buildGuard] ${type === 'queue' ? 'queued' : 'resuming'} ${label} — ${detail.reason}${blocker ? ' on ' + blocker : ''}${usage}${progress}`);
  } else if (type === 'exit') {
    console.error(`[buildGuard] ${label} — ${detail.signal || 'exit ' + detail.code} — ${detail.reason}`);
  }
}

function oomCount() {
  const text = fs.readFileSync(group + (v2 ? '/memory.events' : '/memory.oom_control'), 'utf8');
  const count = /^oom_kill (\d+)$/m.exec(text);
  return count ? Number(count[1]) : null;
}

function cgroupText(name) {
  try { return fs.readFileSync(group + '/' + name, 'utf8'); }
  catch { return ''; }
}

function statBytes(stat, key) {
  const match = new RegExp('^' + key + ' (\\d+)$', 'm').exec(stat);
  return match ? Number(match[1]) : null;
}

/**
 * Working-set usage for admission: raw usage minus clean reclaimable file
 * cache (`inactive_file`). A cgroup with 14+ GiB of leftover page cache and
 * `rss 0` can otherwise hold the paused latch forever, since no build process
 * remains to consume the cache and admission cannot reclaim it without root.
 * Falls back to raw usage when `memory.stat` is unreadable, so a broken
 * controller never silently loosens admission. The kernel's configured hard limit
 * is unchanged; only the pause/resume thresholds use this measure.
 */
export function admissionUsage(usage, stat) {
  const inactive = statBytes(stat, 'inactive_file');
  if (inactive == null || !Number.isSafeInteger(inactive) || inactive < 0) return usage;
  return Math.max(0, usage - inactive);
}

/** No charged process, or no anonymous/shared memory: nothing to wait for. */
export function quiescentCgroup(stat, procs) {
  const rss = statBytes(stat, 'rss') ?? statBytes(stat, 'anon');
  const shmem = statBytes(stat, 'shmem');
  return !(procs ?? '').trim() || (rss === 0 && (shmem ?? 0) === 0);
}

// Preserve the 16/14 GiB thresholds for larger budgets and scale down on
// smaller machines so admission pauses before reaching the kernel cap.
function threshold(previous, limit) {
  return (previous ? resumeGiB : pauseGiB) * Math.min(GiB, limit / 22);
}

export function paused(bytes, previous, limit = 22 * GiB) {
  return bytes >= threshold(previous, limit);
}

function configuredLimit() {
  if (v2) {
    const match = /^MemoryMax=(\d+)G$/m.exec(fs.readFileSync(unit, 'utf8'));
    return Number(match?.[1]) * GiB;
  }
  try { return Number(fs.readFileSync('/run/lean-budget/ram-limit', 'utf8')); }
  catch (error) {
    if (error.code === 'ENOENT') return 22 * GiB; // Older initializer
    throw error;
  }
}

export function isBuild(args) {
  // Fallback for spawnLakeLean on hosts without toolchain wrappers.
  if (!args.at(-1)?.endsWith('.lean') || args.at(-1).startsWith('-')) return false;
  for (let i = 0; i < args.length - 1; i++) {
    if (args[i] === '-j' && /^\d+$/.test(args[i + 1])) { i++; continue; }
    if (!/^(?:--root=.+|-D[\w.]+=.+)$/.test(args[i])) return false;
  }
  return true;
}

export function guardedArgs(args) {
  if (process.platform !== 'linux' || args[0] !== 'env' || args[1] !== 'lean' ||
      !isBuild(args.slice(2)) || (!v2 && !fs.existsSync('/usr/local/sbin/lean-budget-init'))) return args;
  return ['env', process.execPath, launcher, ...args.slice(2)];
}

function lakeCommandIndex(args) {
  let i = 0;
  while (args[i]?.startsWith('-')) {
    const option = args[i++];
    if (['--dir', '-d', '--file', '-f', '-K', '--packages'].includes(option)) i++;
  }
  return i;
}

export function lakeBuildKeys(args) {
  const command = lakeCommandIndex(args);
  if (args[command] !== 'build') return [];
  const targets = new Set();
  for (let i = command + 1; i < args.length; i++) {
    const arg = args[i];
    if (arg === '--') break;
    if (['--dir', '-d', '--file', '-f', '-K', '--packages'].includes(arg)) i++;
    else if (arg && !arg.startsWith('-')) targets.add(arg);
  }
  return targets.size ? [...targets].sort().map(t => 'target:' + t) : ['default'];
}

export function compilationKeys(tool, args) {
  if (tool === 'lake') {
    const i = lakeCommandIndex(args);
    if (args[i] === 'build') return lakeBuildKeys(args);
    if (args[i] !== 'env') return [];
    // guardedArgs substitutes Node + this launcher for the Lean executable.
    if (args[i + 1] === process.execPath && args[i + 2] === launcher) args = args.slice(i + 3);
    else if (path.basename(args[i + 1] ?? '') === 'lean') args = args.slice(i + 2);
    else return [];
  } else if (tool !== 'lean') return [];
  if (!compilation('lean', args) || args.includes('--stdin')) return [];
  for (let i = 0; i < args.length; i++) {
    const arg = args[i];
    if (['-o', '--o', '-i', '--i', '-c', '--c', '-b', '--bc', '-R', '--root'].includes(arg)) {
      i++;
      continue;
    }
    if (arg.startsWith('-') || !arg.endsWith('.lean')) continue;
    try {
      return ['source:' + fs.realpathSync.native(arg)];
    } catch (error) {
      // Let Lean report missing input files.
      if (error.code !== 'ENOENT' && error.code !== 'ENOTDIR') throw error;
      return ['source:' + path.resolve(arg)];
    }
  }
  return [];
}

export function compilation(tool, args) {
  if (tool === 'lake') {
    let i = lakeCommandIndex(args);
    if (args[i] === 'build') return true;
    if (args[i] === 'env' && args[i + 2] === launcher) return true;
    if (args[i] === 'env' && path.basename(args[i + 1] ?? '') === 'lean') i++;
    else if (args[i] !== 'lean') return false;
    args = args.slice(i + 1);
  }
  return !args.some(a => ['--server', '--worker', '--run', '--help', '--version'].includes(a))
    && args.some(a => a.endsWith('.lean') || a === '--stdin');
}

function admit(context, queued) {
  // The open file description is shared with flock and released on close,
  // including on a crash. All PM2 workers and CLI callers share this latch.
  const fd = fs.openSync(state, v2 ? fs.constants.O_CREAT | fs.constants.O_RDWR : 'r+', 0o600);
  try {
    const lock = spawnSync('/usr/bin/flock', ['-x', '3'], { stdio: ['ignore', 'ignore', 'inherit', fd] });
    if (lock.status !== 0) throw new Error('Cannot lock Lean admission');
    const limit = Number(fs.readFileSync(group + (v2 ? '/memory.max' : '/memory.limit_in_bytes'), 'utf8'));
    const usage = Number(fs.readFileSync(group + (v2 ? '/memory.current' : '/memory.usage_in_bytes'), 'utf8'));
    if (limit !== configuredLimit() || !Number.isSafeInteger(limit) || limit <= 0 ||
        !Number.isSafeInteger(usage) || usage < 0)
      throw new Error('Unexpected Lean memory controller configuration');
    const previous = fs.readFileSync(fd, 'utf8') === '1';
    const stat = cgroupText('memory.stat');
    // A slice contains child scopes, so its own cgroup.procs is always empty.
    const procs = v2 ? statBytes(cgroupText('cgroup.events'), 'populated') === 0 ? '' : 'populated'
      : cgroupText('cgroup.procs');
    const effective = admissionUsage(usage, stat);
    const wait = quiescentCgroup(stat, procs) ? false : paused(effective, previous, limit);
    fs.writeSync(fd, wait ? '1' : '0', 0, 'utf8');
    if (wait) {
      if (!queued) event('queue', process.pid, context, {
        usage, effective, reason: `${previous ? 'waiting for below' : 'at least'} ${(threshold(previous, limit) / GiB).toFixed(2)} GiB`,
      });
      return false;
    }
    // The kernel resolves 0 to this process. No PID discovery or migration
    // of existing processes. execve preserves membership across exec.
    if (!v2) fs.writeFileSync(group + '/cgroup.procs', '0');
    if (queued) event('resume', process.pid, context, { usage, effective, reason: 'admission reopened' });
    return true;
  } finally {
    fs.closeSync(fd);
  }
}

// Stay outside the budget and observe the compiler directly. Lake can
// translate a signal into an ordinary nonzero exit code.
async function supervise(args, context, budget, workers) {
  const before = budget ? oomCount() : null;
  const worker = spawn(process.execPath, [launcher, '--compile', ...args], { stdio: 'inherit' });
  workers.add(worker);
  try {
    const [code, signal] = await once(worker, 'exit');
    if (code === 0) return 0;
    const after = budget ? oomCount() : null;
    const groupOomKills = before == null || after == null ? null : after - before;
    const possibleSignal = { 137: 'SIGKILL', 143: 'SIGTERM', 130: 'SIGINT', 129: 'SIGHUP' }[code];
    if (signal || possibleSignal || groupOomKills > 0) {
      const reason = groupOomKills > 0
        ? 'Shared cgroup OOM counter increased; victim PID unknown'
        : signal ? 'Process terminated by signal; cause unknown' : 'Cause unknown';
      event('exit', worker.pid, context, { code, signal, groupOomKills,
        reason: possibleSignal ? `possible ${possibleSignal}, unconfirmed. ${reason}` : reason });
    }
    return code ?? 1;
  } finally {
    workers.delete(worker);
  }
}

export function withThreadLimit(tool, args) {
  if (!compilation(tool, args)) return args;
  let start = 0;
  if (tool === 'lake') {
    const i = lakeCommandIndex(args);
    if (args[i] !== 'env' || path.basename(args[i + 1]) !== 'lean') return args;
    start = i + 2;
  }
  const result = [...args.slice(0, start), '-j', '2'];
  for (let i = start; i < args.length; i++) {
    const arg = args[i];
    if (arg === '--') return result.concat(args.slice(i));
    if (/^(-j|--threads)$/.test(arg) && /^\d+$/.test(args[i + 1])) { i++; continue; }
    if (/^(?:-j=?|--threads=)\d+$/.test(arg)) continue;
    result.push(arg);
  }
  return result;
}

// Lake writes setup files, hashes and traces outside the Lean process.
// Only split plain module lists. Treat installed package artifacts as stable
// for the build window, never as evidence that a local module is fresh.
// --deps-json uses Lake's Lean.parseImports' (including public/meta imports).
// Unknown package builds, facets and options keep the original invocation.
const graphLimit = 4096;
const mtime = file => {
  const s = fs.statSync(file, {throwIfNoEntry:false});
  return s?.isFile() && s.size ? s.mtimeMs : 0;
};

function installedArtifact(name, lean, packages) {
  const root = name.split('.')[0];
  const file = name.replaceAll('.', '/') + '.olean';
  if (['Lean', 'Init', 'Std'].includes(root))
    return path.resolve(path.dirname(lean), '../lib/lean', file);
  if (!['Mathlib','Batteries'].includes(root)) return null;
  const pkg = root.toLowerCase();
  if (!packages.has(pkg)) return null;
  return path.join('.lake/packages', pkg, '.lake/build/lib/lean', file);
}

export function localBuildGraph(binary, args) {
  if (args[0] !== 'build' || args.length < 2 ||
      !args.slice(1).every(name => /^[\p{L}_][\p{L}\p{N}_'.]*$/u.test(name)) ||
      !fs.existsSync('lakefile.toml') || !fs.existsSync('lake-manifest.json') ||
      fs.existsSync('lakefile.lean')) return null;
  const config = fs.readFileSync('lakefile.toml', 'utf8');
  if (/^\s*(?:srcDir|roots|globs|precompileModules|extraDepTargets|defaultFacets|plugins|dynlibs)\s*=/m.test(config))
    return null;
  const libraries = new Set([...config.matchAll(/^\s*\[\[lean_lib\]\]\s+name\s*=\s*"(\w+)"/gm)].map(m => m[1]));
  if (libraries.has('Init') || args.slice(1).some(name => libraries.has(name))) return null;
  const lean = path.resolve(path.dirname(binary), 'lean.budget-original');
  if (!fs.existsSync(lean)) return null;
  const graph = new Map();
  let manifest;
  try { manifest = JSON.parse(fs.readFileSync('lake-manifest.json','utf8')); }
  catch (error) { if (error instanceof SyntaxError) return null; throw error; }
  const packages = new Set();
  if (manifest?.packagesDir === '.lake/packages' && Array.isArray(manifest.packages)) {
    for (const pkg of manifest.packages) {
      if (!['mathlib','batteries'].includes(pkg?.name) || pkg.type !== 'git' || !pkg.rev) continue;
      const head = path.join('.lake/packages',pkg.name,'.git/HEAD');
      if (mtime(head) && fs.readFileSync(head,'utf8').trim() === pkg.rev) packages.add(pkg.name);
    }
  }
  const external = new Map();
  const deadline = Date.now() + 8000;
  let pending = new Set(args.slice(1));
  while (pending.size) {
    const names = [...pending];
    if (Date.now() >= deadline || graph.size + names.length > graphLimit ||
        names.some(name => !libraries.has(name.split('.')[0]))) return null;
    const files = names.map(name => name.replaceAll('.', '/') + '.lean');
    if (files.some(file => !fs.statSync(file, {throwIfNoEntry:false})?.isFile() ||
        fs.realpathSync(file) !== path.resolve(file))) return null;
    const probe = spawnSync(lean, ['-j', '2', '--deps-json', '--stdin'], {
      input: files.join('\n') + '\n', encoding: 'utf8', timeout: 5000, maxBuffer: 8 << 20,
    });
    if (probe.status !== 0) return null;
    let rows;
    try { rows = JSON.parse(probe.stdout).imports; } catch { return null; }
    if (!Array.isArray(rows) || rows.length !== names.length) return null;
    pending = new Set();
    for (const [i, row] of rows.entries()) {
      if (!Array.isArray(row.result?.imports) || row.errors?.length) return null;
      const deps = [], artifacts = [];
      for (const {module: name} of row.result.imports) {
        if (name === 'Init') continue;
        if (!name) return null;
        if (libraries.has(name.split('.')[0])) deps.push(name);
        else {
          const file = installedArtifact(name, lean, packages);
          if (!file || !mtime(file)) return null;
          artifacts.push(file);
        }
      }
      external.set(names[i], artifacts);
      graph.set(names[i], deps);
    }
    for (const name of names) for (const dep of graph.get(name))
      if (!graph.has(dep)) pending.add(dep);
  }
  graph.inputs = {external, lean, lake: binary + '.budget-original'};
  return graph;
}

// A hit is a scheduling hint only. Lake always runs its own freshness checks.
function freshTrace(name, since) {
  const stem = name.replaceAll('.', '/');
  const base = '.lake/build/lib/lean/' + stem;
  const trace = base + '.trace';
  const time = mtime(trace);
  const source = mtime(stem + '.lean');
  if (!source || !time || time < Math.max(since, source)) return 0;
  const data = JSON.parse(fs.readFileSync(trace,'utf8'));
  const out = data?.outputs;
  if (!data?.depHash || data.synthetic !== false || typeof out?.m !== 'boolean' || !Array.isArray(out.o)) return 0;
  const entries = [['olean',out.o[0]], ['ilean',out.i], ['c',out.c]];
  if (out.m) entries.push(['olean.server',out.o[1]], ['olean.private',out.o[2]], ['ir',out.r], ['ir.sig',out.rs]);
  if (out.b) entries.push(['bc',out.b]);
  for (const [ext, desc] of entries) {
    const file = (ext === 'c' || ext === 'bc' ? '.lake/build/ir/' + stem : base) + '.' + ext;
    const stamp = mtime(file);
    if (!stamp || stamp > time || !desc || fs.readFileSync(file+'.hash','utf8').trim()+'.'+ext !== desc) return 0;
  }
  return time;
}

export function sharedKeys(graph, keys) {
  const shared = new Set();
  if (!graph?.inputs || process.env.LEAN_BUILD_SHARED === '0') return shared;
  const {external, lean, lake} = graph.inputs;
  const config = ['lakefile.toml','lake-manifest.json','lean-toolchain',lean,lake].map(mtime);
  if (config.includes(0)) return shared;
  const baseline = Math.max(...config);
  const targets = new Set(keys);
  const times = new Map();
  // Iterative postorder handles deep imports and treats cycles as stale.
  const stack = [...graph.keys()];
  while (stack.length) {
    const name = stack.at(-1);
    const deps = graph.get(name);
    if (!times.has(name)) {
      times.set(name, 0);
      for (const dep of deps) if (!times.has(dep)) stack.push(dep);
      continue;
    }
    stack.pop();
    const key = 'target:' + name;
    if (targets.has(key) || times.get(name) || deps.some(dep => !times.get(dep))) continue;
    try {
      const inputs = external.get(name).map(mtime);
      if (inputs.includes(0)) continue;
      const time = freshTrace(name, Math.max(baseline, ...inputs, ...deps.map(dep => times.get(dep))));
      if (time) { times.set(name, time); shared.add(key); }
    } catch (error) {
      if (!(error instanceof SyntaxError) && !error.code) throw error;
    }
  }
  return shared;
}

function openLock(key) {
  const file = createHash('sha256').update(key).digest('hex') + '.lock';
  return fs.openSync(path.join(lakeLockDir, file), 'a');
}

function tryLock(key, shared = false) {
  const fd = openLock(key);
  const lock = spawnSync('/usr/bin/flock', [shared ? '-s' : '-x','-n', '3'], { stdio: ['ignore', 'ignore', 'inherit', fd] });
  if (lock.status === 0) return fd;
  fs.closeSync(fd);
  if (lock.status === 1) return null;
  throw lock.error ?? Error('Cannot lock ' + key);
}

// flock belongs to the open file description, so the parent retains each
// successful lock after the helper exits, just like /usr/bin/flock above.
const batchLock = `
import sys, fcntl
for fd, mode in enumerate(sys.argv[1], 3):
    try:
        fcntl.flock(fd, fcntl.LOCK_NB | (fcntl.LOCK_SH if mode == 's' else fcntl.LOCK_EX))
        sys.stdout.write('1')
    except BlockingIOError:
        sys.stdout.write('0')
`;

function acquire(all, shared, held, blocked) {
  for (let i = 0; i < all.length; i += 256) {
    const chunk = all.slice(i, i + 256);
    if (chunk.length < 8 || !fs.existsSync('/usr/bin/python3')) {
      for (const key of chunk) {
        const fd = tryLock(key, shared.has(key));
        if (fd == null) blocked.add(key);
        else held.set(key, fd);
      }
      continue;
    }
    for (const key of chunk) held.set(key, openLock(key));
    const modes = chunk.map(k => shared.has(k) ? 's' : 'x').join('');
    const result = spawnSync('/usr/bin/python3', ['-I','-S','-c',batchLock,modes], {
      stdio: ['ignore','pipe','inherit', ...chunk.map(k => held.get(k))], encoding:'utf8',
    });
    if (result.status !== 0 || result.stdout.length !== chunk.length || /[^01]/.test(result.stdout))
      throw result.error ?? Error('Cannot acquire Lake lock batch');
    chunk.forEach((key,j) => {
      if (result.stdout[j] === '0') {
        fs.closeSync(held.get(key));
        held.delete(key);
        blocked.add(key);
      }
    });
  }
}

// Only retain reservations needed by runnable targets. A queued target
// never holds a dependency hostage, even if it shares one with a sibling.
function reserve(keys, graph, split) {
  const held = new Map();
  const blocked = new Set();
  const all = graph ? [...graph.keys()].map(name => 'target:' + name).sort() : keys;
  const shared = sharedKeys(graph, keys);
  try {
    acquire(all, shared, held, blocked);
    // A writer may have changed the artifacts between inspection and lock.
    if (shared.size) {
      const fresh = sharedKeys(graph, keys);
      for (const key of shared) if (held.has(key) && !fresh.has(key)) {
        fs.closeSync(held.get(key));
        held.delete(key);
        blocked.add(key);
      }
    }
  } catch (error) {
    for (const fd of held.values()) fs.closeSync(fd);
    throw error;
  }
  const blocker = blocked.values().next().value;
  if (!blocker) return { held, ready: keys };
  if (split) {
    // Propagate contention to consumers, including transitive imports.
    const parents = new Map();
    for (const [name, deps] of graph) for (const dep of deps) {
      const key = 'target:' + dep;
      if (!parents.has(key)) parents.set(key, []);
      parents.get(key).push('target:' + name);
    }
    for (const key of blocked) for (const parent of parents.get(key) ?? []) blocked.add(parent);
  }
  const ready = split ? keys.filter(key => !blocked.has(key)) : [];
  const needed = closure(graph, ready);
  for (const [key, fd] of held) if (!needed.has(key.slice(7))) {
    fs.closeSync(fd);
    held.delete(key);
  }
  return { held, ready, blocker, reader: shared.has(blocker) };
}

function closure(graph, keys) {
  const names = new Set(keys.map(key => key.slice(7)));
  for (const name of names) for (const dep of graph.get(name)) names.add(dep);
  const subgraph = new Map([...names].map(name => [name, graph.get(name)]));
  subgraph.inputs = graph?.inputs;
  return subgraph;
}

async function runGuarded(invocation, keys, context, budget, graph) {
  // Private handshake with blast_radius. Never interpret a Lake exit code
  // as contention. Only a closed graph can safely participate in a bypass.
  const probe = keys.length === 1 && process.env.LEAN_BLAST_PROBE &&
    keys[0] === 'target:' + process.env.LEAN_BLAST_PROBE;
  const localOnly = process.env.LEAN_BLAST_LOCAL_ONLY === '1';
  delete process.env.LEAN_BLAST_PROBE;
  delete process.env.LEAN_BLAST_LOCAL_ONLY;
  if (probe && localOnly && !graph) {
    fs.writeSync(3, 'unknown\n');
    process.exitCode = 75;
    return;
  }
  fs.mkdirSync(lakeLockDir, { recursive: true });
  const workers = new Set();
  const batches = [];
  const signals = ['SIGTERM', 'SIGINT', 'SIGHUP'];
  let cancelled = false;
  let status = 0;
  const cancel = signal => {
    cancelled = true;
    for (const worker of workers) worker.kill(signal);
    if (!workers.size) process.kill(process.pid, signal);
  };
  const start = async (args, label, held) => {
    try {
      const code = await supervise(args, label, budget, workers);
      if (code && !status) status = code;
    } catch (error) {
      console.error('[buildGuard]', error.message);
      status ||= 1;
    } finally {
      for (const fd of held.values()) fs.closeSync(fd);
    }
  };
  for (const signal of signals) process.once(signal, cancel);
  try {
    let queued = false;
    for (;;) {
      const { held, ready, blocker, reader } = reserve(keys, graph, !!graph && !batches.length);
      if (probe && graph && blocker && !held.size) {
        fs.writeSync(3, 'busy\n');
        status = 75;
        break;
      }
      if (blocker && !queued) {
        event('queue', process.pid, context, { reason: 'waiting for build lock', key: blocker,
          ...(ready.length ? { ready: ready.length } : {}) });
        queued = true;
      }
      if (!blocker && queued) event('resume', process.pid, context, { reason: 'build locks acquired' });
      if (!blocker || ready.length) {
        const selected = new Set(ready);
        const args = blocker || batches.length
          ? [...invocation.slice(0, 3), ...invocation.slice(3).filter(name => selected.has('target:' + name))]
          : invocation;
        batches.push(start(args, args === invocation ? context : buildContext(args.slice(2), ready), held));
        if (!blocker) break;
        keys = keys.filter(key => !selected.has(key));
        graph = closure(graph, keys);
        continue;
      }
      // Poll only the blocking key. The ready batch can itself hold a
      // dependency needed by the deferred batch. Lake checks freshness
      // after acquiring that dependency, even if its first build failed.
      while (!cancelled && !status) {
        await delay(200 + Math.random() * 100);
        const fd = tryLock(blocker, reader);
        if (fd != null) { fs.closeSync(fd); break; }
      }
      if (cancelled || status) break;
    }
  } finally {
    await Promise.all(batches);
    for (const signal of signals) process.off(signal, cancel);
    process.exitCode = status || (cancelled ? 1 : 0);
  }
}

function buildContext(args, targets) {
  const file = args.join(' ');
  return { file, label: file.length > 120 && targets.length > 1 ? `build (${targets.length} targets)` : file };
}

async function launch(invocation, compile, enrolled = false) {
  const wrapped = invocation[0] === '--tool';
  const args = wrapped ? invocation.slice(2) : invocation;
  const binary = wrapped ? invocation[1] : fs.realpathSync(path.join(process.env.LEAN_SYSROOT, 'bin/lean'));
  const tool = path.basename(binary);
  if (!['lake', 'lean'].includes(tool) || typeof process.execve !== 'function')
    throw new Error('Expected Lean or Lake and Node with execve');
  if (!wrapped && (!isBuild(args) || fs.realpathSync(process.env.LEAN) !== binary))
    throw new Error('Expected a Lake compiler invocation');
  const membership = fs.readFileSync('/proc/self/cgroup', 'utf8');
  const inSlice = /^0::.*\/leanbuild\.slice\//m.test(membership);
  if (enrolled && !inSlice) throw Error('Lean worker was not enrolled in the user slice');
  const inherited = v2 ? inSlice : /^\d+:memory:\/lean-build$/m.test(membership);
  // Without memory accounting, still serialize Lake targets and source checks.
  // Elan invokes the wrapper again, so propagate lock ownership to children.
  const budget = v2 || fs.existsSync('/sys/fs/cgroup/memory/memory.memsw.limit_in_bytes') ||
    fs.existsSync(group + '/memory.limit_in_bytes');
  const managed = !inherited && compilation(tool, args) &&
    (budget || process.env.LEAN_LOCK_ROOT !== lakeLockDir);
  const build = tool === 'lake' && args[lakeCommandIndex(args)] === 'build';
  const source = !build && args.findLast(a => a.endsWith('.lean'));
  const targets = build ? lakeBuildKeys(args) : [];
  const context = buildContext(source ? [path.resolve(source)] : args, targets);
  if (managed && !compile) {
    const keys = build ? targets : compilationKeys(tool, args);
    if (v2) selectSlice();
    let graph = null;
    if (build) {
      try { graph = localBuildGraph(binary, args); }
      catch (error) {
        // A concurrently moved source may have vanished during inspection.
        if (!['ENOENT', 'ENOTDIR', 'EACCES'].includes(error.code)) throw error;
      }
    }
    return runGuarded(invocation, keys, context, budget, graph);
  }
  if (managed && !budget) {
    process.env.LEAN_LOCK_ROOT = lakeLockDir;
  } else if (managed) {
    if (v2) selectSlice();
    let queued = false;
    try {
      while (!admit(context, queued)) {
        queued = true;
        await delay(1000);
      }
      if (v2) {
        process.execve('/usr/bin/systemd-run', ['systemd-run','--user','--scope','--quiet',
          '--slice=' + slice,'--',process.execPath,launcher,'--enrolled',...invocation], process.env);
      }
    } catch (error) {
      event('reject', process.pid, context, { reason: error.message });
      throw error;
    }
  }
  // Apply once at exec, after lock acquisition and any systemd re-entry.
  process.env.LEAN_NUM_THREADS = '2';
  process.execve(wrapped ? binary + '.budget-original' : binary,
    [binary, ...withThreadLimit(tool, args)], process.env);
}

if (process.argv[1] === launcher) {
  const compile = process.argv[2] === '--compile';
  const enrolled = process.argv[2] === '--enrolled';
  await launch(process.argv.slice(compile || enrolled ? 3 : 2), compile, enrolled);
}
