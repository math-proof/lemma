// Linux memory v1. The root-owned initializer is installed only on managed hosts.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawn, spawnSync } from 'node:child_process';
import { setTimeout as delay } from 'node:timers/promises';

const group = '/sys/fs/cgroup/memory/lean-build';
const state = '/run/lean-budget/paused';
const launcher = fileURLToPath(import.meta.url);
const GiB = 2 ** 30;
const log = path.resolve(path.dirname(launcher), '../../tmp/lean-build-guard.log');

function event(type, pid, file, detail) {
  const record = { timestamp: new Date().toISOString(), event: type, pid, file, ...detail };
  fs.appendFileSync(log, JSON.stringify(record) + '\n', { mode: 0o600 });
}

function oomCount() {
  const text = fs.readFileSync(group + '/memory.oom_control', 'utf8');
  const count = /^oom_kill (\d+)$/m.exec(text);
  return count ? Number(count[1]) : null;
}

export function paused(bytes, previous) {
  return bytes >= (previous ? 18 : 20) * GiB;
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
      !isBuild(args.slice(2)) || !fs.existsSync('/usr/local/sbin/lean-budget-init')) return args;
  return ['env', process.execPath, launcher, ...args.slice(2)];
}

export function compilation(tool, args) {
  if (tool === 'lake') {
    let i = 0;
    while (args[i]?.startsWith('-')) {
      const option = args[i++];
      if (['--dir', '-d', '--file', '-f', '-K', '--packages'].includes(option)) i++;
    }
    if (args[i] === 'build') return true;
    if (args[i] === 'env' && args[i + 2] === launcher) return true;
    if (args[i] === 'env' && path.basename(args[i + 1] ?? '') === 'lean') i++;
    else if (args[i] !== 'lean') return false;
    args = args.slice(i + 1);
  }
  return !args.some(a => ['--server', '--worker', '--run', '--help', '--version'].includes(a))
    && args.some(a => a.endsWith('.lean') || a === '--stdin');
}

function admit(file, queued) {
  // The open file description is shared with flock and released on close,
  // including on a crash. All PM2 workers and CLI callers share this latch.
  const fd = fs.openSync(state, 'r+');
  try {
    const lock = spawnSync('/usr/bin/flock', ['-x', '3'], { stdio: ['ignore', 'ignore', 'inherit', fd] });
    if (lock.status !== 0) throw new Error('Cannot lock Lean admission');
    const limit = Number(fs.readFileSync(group + '/memory.limit_in_bytes', 'utf8'));
    const usage = Number(fs.readFileSync(group + '/memory.usage_in_bytes', 'utf8'));
    if (limit !== 22 * GiB || !Number.isSafeInteger(usage) || usage < 0)
      throw new Error('Unexpected Lean memory controller configuration');
    const previous = fs.readFileSync(fd, 'utf8') === '1';
    const wait = paused(usage, previous);
    fs.writeSync(fd, wait ? '1' : '0', 0, 'utf8');
    if (wait) {
      if (!queued) event('queue', process.pid, file, {
        usage, reason: previous ? 'waiting for below 18 GiB' : 'at least 20 GiB',
      });
      return false;
    }
    // The kernel resolves 0 to this process. No PID discovery or migration
    // of existing processes. execve preserves membership across exec.
    fs.writeFileSync(group + '/cgroup.procs', '0');
    if (queued) event('resume', process.pid, file, { usage, reason: 'admission reopened' });
    return true;
  } finally {
    fs.closeSync(fd);
  }
}

// Stay outside the budget and observe the compiler directly. Lake can
// translate a signal into an ordinary nonzero exit code.
function supervise(args, file) {
  fs.mkdirSync(path.dirname(log), { recursive: true });
  const before = oomCount();
  const worker = spawn(process.execPath, [launcher, '--compile', ...args], { stdio: 'inherit' });
  for (const signal of ['SIGTERM', 'SIGINT', 'SIGHUP']) {
    process.once(signal, () => worker.kill(signal));
  }
  worker.on('exit', (code, signal) => {
    process.exitCode = code ?? 1;
    if (code === 0 && !signal) return;
    const after = oomCount();
    const groupOomKills = before == null || after == null ? null : after - before;
    // Ordinary diagnostics belong to the compiler. The counter is shared
    // across builds and cannot identify which process the kernel killed.
    if (!signal && !(groupOomKills > 0)) return;
    const reason = groupOomKills > 0
      ? 'Shared cgroup OOM counter increased; victim PID unknown'
      : 'Process terminated by signal; cause unknown';
    event('exit', worker.pid, file, { code, signal, groupOomKills, reason });
  });
}

if (process.argv[1] === launcher) {
  const compile = process.argv[2] === '--compile';
  const invocation = process.argv.slice(compile ? 3 : 2);
  const wrapped = invocation[0] === '--tool';
  const args = wrapped ? invocation.slice(2) : invocation;
  const binary = wrapped ? invocation[1] : fs.realpathSync(path.join(process.env.LEAN_SYSROOT, 'bin/lean'));
  const tool = path.basename(binary);
  if (!['lake', 'lean'].includes(tool) || typeof process.execve !== 'function')
    throw new Error('Expected Lean or Lake and Node with execve');
  if (!wrapped && (!isBuild(args) || fs.realpathSync(process.env.LEAN) !== binary))
    throw new Error('Expected a Lake compiler invocation');
  const inherited = /^\d+:memory:\/lean-build$/m.test(fs.readFileSync('/proc/self/cgroup', 'utf8'));
  const managed = !inherited && compilation(tool, args);
  const source = args.findLast(a => a.endsWith('.lean'));
  const file = source ? path.resolve(source) : args.join(' ');
  if (managed && !compile) {
    supervise(invocation, file);
  } else {
    if (managed) {
      let queued = false;
      try {
        while (!admit(file, queued)) {
          queued = true;
          await delay(1000);
        }
      } catch (error) {
        event('reject', process.pid, file, { reason: error.message });
        throw error;
      }
    }
    process.execve(wrapped ? binary + '.budget-original' : binary, [binary, ...args], process.env);
  }
}
