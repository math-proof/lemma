// Linux memory budgets: a systemd user slice on v2 or the WSL v1 group.
import fs from 'node:fs';
import { createHash } from 'node:crypto';
import path from 'node:path';
import { homedir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { spawn, spawnSync } from 'node:child_process';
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
    console.error(`[buildGuard] ${type === 'queue' ? 'queued' : 'resuming'} ${label} — ${detail.reason}${blocker ? ' on ' + blocker : ''}${usage}`);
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
function supervise(args, context, budget) {
  fs.mkdirSync(path.dirname(log), { recursive: true });
  const before = budget ? oomCount() : null;
  const worker = spawn(process.execPath, [launcher, '--compile', ...args], { stdio: 'inherit' });
  for (const signal of ['SIGTERM', 'SIGINT', 'SIGHUP']) {
    process.once(signal, () => worker.kill(signal));
  }
  worker.on('exit', (code, signal) => {
    process.exitCode = code ?? 1;
    if (code === 0 && !signal) return;
    const after = budget ? oomCount() : null;
    const groupOomKills = before == null || after == null ? null : after - before;
    // Ordinary diagnostics belong to the compiler. The counter is shared
    // across builds and cannot identify which process the kernel killed.
    const possibleSignal = { 137: 'SIGKILL', 143: 'SIGTERM', 130: 'SIGINT', 129: 'SIGHUP' }[code];
    if (!signal && !possibleSignal && !(groupOomKills > 0)) return;
    const reason = groupOomKills > 0
      ? 'Shared cgroup OOM counter increased; victim PID unknown'
      : signal ? 'Process terminated by signal; cause unknown' : 'Cause unknown';
    event('exit', worker.pid, context, { code, signal, groupOomKills,
      reason: possibleSignal ? `possible ${possibleSignal}, unconfirmed. ${reason}` : reason });
  });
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

// flock shares the open file description with this supervisor. Keep each
// descriptor until supervisor exit, without passing it to the compiler.
async function acquireLocks(keys, context) {
  fs.mkdirSync(lakeLockDir, { recursive: true });
  let queued = false;
  for (const key of keys) {
    const hash = createHash('sha256').update(key).digest('hex');
    const fd = fs.openSync(path.join(lakeLockDir, hash + '.lock'), 'a');
    const stdio = ['ignore', 'ignore', 'inherit', fd];
    const lock = spawnSync('/usr/bin/flock', ['-n', '3'], { stdio });
    if (lock.status === 0) continue;
    if (lock.status !== 1) throw lock.error ?? Error('Cannot lock ' + key);
    if (!queued) event('queue', process.pid, context, { reason: 'waiting for build lock', key });
    queued = true;
    await new Promise((resolve, reject) => {
      const waiter = spawn('/usr/bin/flock', ['3'], { stdio });
      const cancel = signal => {
        waiter.kill();
        process.kill(process.pid, signal);
      };
      const signals = ['SIGTERM', 'SIGINT', 'SIGHUP'];
      for (const signal of signals) process.once(signal, cancel);
      waiter.once('error', reject);
      waiter.once('exit', code => {
        for (const signal of signals) process.off(signal, cancel);
        if (code === 0) resolve();
        else reject(Error('Cannot lock ' + key));
      });
    });
  }
  if (queued) event('resume', process.pid, context, { reason: 'build locks acquired' });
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
  const file = source ? path.resolve(source) : args.join(' ');
  const targets = build ? lakeBuildKeys(args) : [];
  const context = { file, label: file.length > 120 && targets.length > 1
    ? `build (${targets.length} targets)` : file };
  if (managed && !compile) {
    const keys = build ? targets : compilationKeys(tool, args);
    if (keys.length) await acquireLocks(keys, context);
    if (v2) selectSlice();
    return supervise(invocation, context, budget);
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
