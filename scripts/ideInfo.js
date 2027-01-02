#!/usr/bin/env node
/**
 * ideInfo.js — report which coding IDE launched a given WSL process.
 * Usage: node scripts/ideInfo.js <pid> [pid...]
 */
import { fileURLToPath, pathToFileURL } from 'node:url';
import fs from 'node:fs';
import { spawnSync } from 'node:child_process';

const USAGE = [
  'Usage: node scripts/ideInfo.js [--verbose]',
  '       node scripts/ideInfo.js <pid> [pid...]',
  '       node scripts/ideInfo.js <label>        (Trae|Qoder|CodeBuddy|Codex|Cursor|GrokBot|Unknown)',
  '       node scripts/ideInfo.js <Trae|CodeBuddy|Cursor|Qoder|Codex> --kill [--dry-run]',
  'Cleanup requires a closed Windows IDE. Preview with --dry-run alone or alongside --kill.',
  'Only idle WSL servers or detached runtimes at least 5 minutes old receive SIGTERM.',
  'Codex: detached native app-server or mcp-server only. Shells, scripts and builds are preserved.',
  '',
  'Output: one line per PID: "pid<TAB>owner"',
  '        owner ∈ Trae | Qoder | CodeBuddy | Codex | Cursor | GrokBot | Unknown',
  'Label mode: pid, pssMiB, anonMiB, fileMiB, shmemMiB, rssFallbackMiB, anonRssFallbackMiB (tab-separated, no header).',
  'No arguments: owner, procs, anonEstMiB (estimated anonymous RAM), fileMiB (file-backed PSS).',
  '--verbose: show all nine per-IDE columns, including PSS and RSS fallback details.',
  'Both reports rank by anonMiB + anonRssFallbackMiB, then measured PSS.',
  'PSS apportions shared memory. File-backed pages can also be counted as system cache.',
  'Unreadable PSS is excluded from PSS totals. Its RSS estimate may double-count shared pages.',
  'PID ownership is inferred from the WSL session launch time and Windows parent chain.',
  'Ambiguous or missing matches use Linux IDE markers, otherwise Unknown.',
  'Options: -h, --help   show this help and exit',
  '',
  'Exit codes: 0 normal; 1 cleanup blocked or failed; 2 usage error.',
].join('\n');

const CLK_TCK = 100;                  // typical Linux USER_HZ; unit of starttime in /proc/<pid>/stat
const PS_TIMEOUT_MS = 10000;          // timeout for the PowerShell call
const WSL_TIME_TOLERANCE_MS = 3000; // allow WSL startup and whole-second btime rounding
const MAX_WIN_ANCESTOR_DEPTH = 16;

// Output order of owner labels; Unknown collects everything unattributed
const ORDER = ['Trae', 'Qoder', 'CodeBuddy', 'Codex', 'Cursor', 'GrokBot', 'Unknown'];
const LABEL_BY_LOWER = new Map(ORDER.map((owner) => [owner.toLowerCase(), owner]));

// Windows executable name -> owner
const NAME_MAP = [
  [/^trae cn\.exe$/i, 'Trae'],
  [/^trae\.exe$/i, 'Trae'],
  [/^qoder\.exe$/i, 'Qoder'],
  [/^codebuddy cn\.exe$/i, 'CodeBuddy'],
  [/^codebuddy\.exe$/i, 'CodeBuddy'],
  [/^codex\.exe$/i, 'Codex'],
  [/^cursor\.exe$/i, 'Cursor'],
  [/^grokbot/i, 'GrokBot'],
  [/^grok/i, 'GrokBot'],
];

// Fallback markers in Linux command lines (matched in order, first hit wins)
const MARKERS = [
  ['.codebuddy/shell-snapshots', 'CodeBuddy'],
  ['.codebuddy-server', 'CodeBuddy'],
  ['.trae-cn-server', 'Trae'],
  ['.cursor-server', 'Cursor'],
  ['.qoder', 'Qoder'],
];

// ---------- name mapping ----------

function ownerOfWindowsName(name) {
  for (const [re, owner] of NAME_MAP) if (re.test(name)) return owner;
  return null;
}

function ownerOfMarkers(chain) {
  for (const node of chain) {
    if (/^(?:\S*\/)?codex (?:app-server|mcp-server)(?: |$)/.test(node.cmd)) return 'Codex';
    const cmd = node.cmd.toLowerCase();
    const matches = new Set(MARKERS.filter(([needle]) => cmd.includes(needle)).map(([, owner]) => owner));
    if (matches.size) return matches.size === 1 ? [...matches][0] : 'Unknown';
  }
  return 'Unknown';
}

// ---------- /proc readers ----------

function procInfo(pid) {
  let status;
  try {
    status = fs.readFileSync(`/proc/${pid}/status`, 'utf8');
  } catch {
    return null;
  }
  const nameMatch = /^Name:\s*(.*)$/m.exec(status);
  const ppidMatch = /^PPid:\s*(\d+)/m.exec(status);
  const rssMatch = /^VmRSS:\s*(\d+)\s*kB/m.exec(status);
  let cmd = '';
  try {
    cmd = fs.readFileSync(`/proc/${pid}/cmdline`, 'utf8').split('\0').filter(Boolean).join(' ');
  } catch {
    /* process already exited or unreadable, leave cmd empty */
  }
  return {
    pid,
    name: nameMatch ? nameMatch[1].trim() : '',
    ppid: ppidMatch ? Number(ppidMatch[1]) : 0,
    cmd,
    anonRssKb: Number(/^RssAnon:\s*(\d+)/m.exec(status)?.[1] ?? 0),
    rssKb: rssMatch ? Number(rssMatch[1]) : 0,
  };
}

export function parseMemory(raw, rssKb, anonRssKb) {
  const fields = Object.fromEntries([...raw.matchAll(/^(Pss(?:_Anon|_File|_Shmem)?):\s*(\d+)/gm)]
    .map(([, key, value]) => [key, Number(value)]));
  if (fields.Pss == null) return { rssFallback: rssKb, anonRssFallback: anonRssKb };
  return { pss: fields.Pss, anon: fields.Pss_Anon, file: fields.Pss_File, shmem: fields.Pss_Shmem };
}

function procMemoryKb(pid, { rssKb, anonRssKb }) {
  try {
    return parseMemory(fs.readFileSync('/proc/' + pid + '/smaps_rollup', 'utf8'), rssKb, anonRssKb);
  } catch (err) {
    // Never substitute stale RSS for a process which exited during collection.
    if (err.code === 'ENOENT' || err.code === 'ESRCH') return null;
    return { rssFallback: rssKb, anonRssFallback: anonRssKb };
  }
}

/** Whether this is the WSL-side init (/init) node — anything above it is a Windows process. */
function isWslInit(info) {
  return /(^|\/)init$/.test(info.cmd.split(' ')[0] || '');
}

/** Return the ancestor chain from pid up to the boundary (boundary node included); boundary = /init, pid 1, or unreadable. */
function ancestry(pid, snap) {
  const chain = [];
  const seen = new Set();
  let cur = pid;
  while (cur > 0 && chain.length < 64 && !seen.has(cur)) {
    seen.add(cur);
    const info = snap.get(cur);
    if (!info) break;
    chain.push(info);
    if (isWslInit(info) || cur === 1) break;
    cur = info.ppid;
  }
  return chain;
}

/** Field 22 (starttime) of /proc/<pid>/stat: clock ticks since boot. */
function procStartTicks(pid) {
  let raw;
  try {
    raw = fs.readFileSync(`/proc/${pid}/stat`, 'utf8');
  } catch {
    return null;
  }
  const close = raw.lastIndexOf(')');
  if (close < 0) return null;
  const fields = raw.slice(close + 2).split(' ');
  // fields[0] is field 3 (state), so field 22 (starttime) is fields[19]
  const ticks = Number(fields[19]);
  return Number.isFinite(ticks) ? ticks : null;
}

function bootTimeSec() {
  try {
    const m = /^btime\s+(\d+)/m.exec(fs.readFileSync('/proc/stat', 'utf8'));
    return m ? Number(m[1]) : null;
  } catch {
    return null;
  }
}

// ---------- Windows process table ----------

function creationMs(value) {
  if (value == null) return NaN;
  if (typeof value === 'number') return value;
  if (typeof value === 'object') return creationMs(value.value != null ? value.value : value.DateTime);
  const cim = /\/Date\((-?\d+)\)\//.exec(value);
  if (cim) return Number(cim[1]);
  const t = Date.parse(value);
  return Number.isFinite(t) ? t : NaN;
}

function windowsProcessTable() {
  const psCommand = [
    '$ErrorActionPreference="Stop";',
    '[Console]::OutputEncoding=[Text.Encoding]::UTF8;',
    'Get-CimInstance Win32_Process |',
    'Select-Object ProcessId,ParentProcessId,Name,CreationDate,CommandLine |',
    'ConvertTo-Json -Compress',
  ].join(' ');
  const res = spawnSync('powershell.exe', ['-NoProfile', '-Command', psCommand], {
    timeout: PS_TIMEOUT_MS,
    maxBuffer: 128 * 1024 * 1024,
    encoding: 'utf8',
    windowsHide: true,
  });
  if (res.error || res.status !== 0 || !res.stdout) return null;
  try {
    const parsed = JSON.parse(res.stdout.replace(/^\uFEFF/, ''));
    return Array.isArray(parsed) ? parsed : [parsed];
  } catch {
    return null;
  }
}

function matchesDistro(cmd, distro) {
  // Only launcher options count. The command itself may mention another distro.
  const args = String(cmd || '').match(/"[^"]*"|[^\s"]+/g) || [];
  for (let i = 1; i < args.length; i++) {
    const arg = args[i].replaceAll('"', '').toLowerCase();
    if (arg === '-d' || arg === '--distribution' || arg.startsWith('--distribution=')) {
      const name = arg.includes('=') ? arg.split('=')[1] : args[i + 1]?.replaceAll('"', '').toLowerCase();
      return !distro || name === distro.toLowerCase();
    }
    if (['-u', '--user', '--cd'].includes(arg)) i++;
    else if (!arg.startsWith('-') || ['--', '-e', '--exec'].includes(arg)) break;
  }
  return true; // default distro is possible
}

function ownerFromWindowsAncestry(proc, byPid) {
  let cur = proc;
  const seen = new Set();
  for (let depth = 0; cur && depth < MAX_WIN_ANCESTOR_DEPTH; depth++) {
    const pidNum = Number(cur.ProcessId);
    if (seen.has(pidNum)) break;
    seen.add(pidNum);
    const owner = ownerOfWindowsName(String(cur.Name || ''));
    if (owner) return owner;
    const parent = byPid.get(Number(cur.ParentProcessId));
    if (parent && creationMs(parent.CreationDate) > creationMs(cur.CreationDate)) break; // reused PID
    cur = parent;
  }
  return 'Unknown';
}

export function ownerFromWindows(startMs, distro, table) {
  if (!table?.length || !Number.isFinite(startMs)) return 'Unknown';
  const byPid = new Map(table.map(p => [Number(p.ProcessId), p]));
  const owners = new Set();
  for (const p of table) {
    if (!/^wsl\.exe$/i.test(p.Name)) continue;
    const parent = byPid.get(Number(p.ParentProcessId));
    if (/^wsl\.exe$/i.test(parent?.Name)) continue;
    const delta = creationMs(p.CreationDate) - startMs;
    // /proc/stat btime truncates up to one second. A later launch cannot own this session.
    if (!Number.isFinite(delta) || delta > 1000 || delta < -WSL_TIME_TOLERANCE_MS) continue;
    if (matchesDistro(p.CommandLine, distro)) owners.add(ownerFromWindowsAncestry(p, byPid));
  }
  return owners.size === 1 ? [...owners][0] : 'Unknown';
}

// ---------- per-PID decision ----------

/** Fetch the Windows process table once per run; a null table means attribution is degraded. */
function ensureWindowsTable(ctx) {
  if (ctx.windowsTableLoaded) return;
  ctx.windowsTable = windowsProcessTable();
  ctx.windowsTableLoaded = true;
  ctx.boot = bootTimeSec();
}

// Cache only the Windows match for a session. Linux markers belong to a
// particular ancestry path and must never propagate to parents or siblings.
export function resolveOwner(pid, snap, ctx) {
  const chain = ancestry(pid, snap);
  const boundary = chain.at(-1);
  if (boundary && isWslInit(chain[0])) return 'Unknown';
  if (!boundary || chain.length < 2 || !isWslInit(boundary)) return ownerOfMarkers(chain);
  const root = chain.at(-2);
  ensureWindowsTable(ctx);
  if (!ctx.sessions.has(root.pid)) {
    const ticks = procStartTicks(root.pid);
    const start = ticks == null || ctx.boot == null ? NaN : ctx.boot * 1000 + ticks * 1000 / CLK_TCK;
    ctx.sessions.set(root.pid, ownerFromWindows(start, process.env.WSL_DISTRO_NAME, ctx.windowsTable));
  }
  const owner = ctx.sessions.get(root.pid);
  return owner === 'Unknown' ? ownerOfMarkers(chain) : owner;
}

// ---------- memory report (default mode, no arguments) ----------

function listPids() {
  try {
    return fs
      .readdirSync('/proc')
      .filter((n) => /^\d+$/.test(n))
      .map(Number);
  } catch {
    return [];
  }
}

/** One /proc snapshot shared by the aggregate and per-label reports. */
function procSnapshot() {
  const snap = new Map();
  for (const pid of listPids()) {
    const info = procInfo(pid);
    if (info) snap.set(pid, info);
  }
  return snap;
}

const columns = ['pss', 'anon', 'file', 'shmem', 'rssFallback', 'anonRssFallback'];
const anonymous = row => (row.anon ?? 0) + (row.anonRssFallback ?? 0);
const rank = (a, b) => anonymous(b) - anonymous(a) || (b.pss || 0) - (a.pss || 0);
const format = (row, keys = columns) => keys.map(key => row[key] == null ? '-' : (row[key] / 1024).toFixed(1)).join('\t');

function memoryRows(ctx) {
  if (ctx.rows) return ctx.rows;
  ctx.rows = [];
  for (const [pid, info] of ctx.snap) {
    const mem = procMemoryKb(pid, info);
    if (mem) ctx.rows.push({ pid, owner: resolveOwner(pid, ctx.snap, ctx), ...mem });
  }
  return ctx.rows;
}

export function memoryReport(rows, verbose = false) {
  const stats = new Map(ORDER.map(owner => [owner, { owner, procs: 0,
    ...Object.fromEntries(columns.map(key => [key, 0])) }]));
  for (const item of rows) {
    const row = stats.get(item.owner);
    row.procs++;
    for (const key of columns) row[key] += item[key] ?? 0;
  }
  const keys = verbose ? columns : ['file'];
  return ['owner\tprocs\tanonEstMiB\t' + keys.map(k => k + 'MiB').join('\t'),
    ...[...stats.values()].sort(rank).map(r => r.owner + '\t' + r.procs + '\t' + (anonymous(r) / 1024).toFixed(1) + '\t' + format(r, keys))].join('\n');
}

function labelReport(label, ctx) {
  return memoryRows(ctx).filter(r => r.owner === label)
    .sort((a, b) => rank(a, b) || a.pid - b.pid)
    .map(r => r.pid + '\t' + format(r));
}

// ---------- CLI ----------

/** Answer a label query that matched no PID, and explain a degraded Windows-side lookup. */
function noMatchMessage(label, ctx) {
  const base = `No PIDs owned by ${label}`;
  if (ctx.windowsTableLoaded && !ctx.windowsTable) {
    return `${base} (attribution degraded: Windows process table unavailable, only command-line markers were used)`;
  }
  return base;
}

const cleanupLabels = new Set(['Trae', 'CodeBuddy', 'Cursor', 'Qoder', 'Codex']);

function cleanupHelper(label, candidates) {
  const helper = fileURLToPath(new URL('./ideCleanup.py', import.meta.url));
  const result = spawnSync('/usr/bin/python3', ['-I', helper, label], {
    input: JSON.stringify(candidates), encoding: 'utf8', timeout: 15000,
  });
  if (result.error || result.status !== 0) throw new Error(result.stderr || 'cleanup check failed');
  return JSON.parse(result.stdout);
}

// Never use the reporting heuristic (timestamps or command substrings) to signal a PID.
export function cleanup(args, readWindows = windowsProcessTable, helper = cleanupHelper, log = console.log) {
  const labels = args.filter(a => !['--dry-run', '--kill'].includes(a));
  const label = LABEL_BY_LOWER.get(labels[0]?.toLowerCase());
  if (labels.length !== 1 || !cleanupLabels.has(label) || new Set(args).size !== args.length) {
    log('Usage: ideInfo.js <' + [...cleanupLabels].join('|') + '> --kill [--dry-run]');
    return 2;
  }
  function requireClosed() {
    const table = readWindows();
    if (!table?.some(p => p?.ProcessId === 4 && p.Name === 'System') ||
        table.some(p => !p?.Name || !Number.isInteger(p.ProcessId))) {
      throw new Error('cannot verify Windows process list');
    }
    if (table.some(p => ownerOfWindowsName(p.Name) === label ||
        p.Name.toLowerCase().startsWith(label.toLowerCase()))) {
      throw new Error(label + ' is running on Windows');
    }
  }
  try {
    requireClosed();
    const preview = helper(label, null);
    const eligible = preview.filter(p => !p.reason);
    for (const p of preview) log(p.reason ? 'KEEP ' + p.pid + ' ' + p.reason : 'WOULD STOP ' + p.pid);
    if (!eligible.length) log(label === 'Codex'
      ? 'No eligible detached Codex app-server or mcp-server. Shells, scripts and builds are excluded.'
      : 'No eligible ' + label + ' processes.');
    if (!eligible.length || args.includes('--dry-run') || !args.includes('--kill')) return 0;
    requireClosed();
    const results = helper(label, eligible);
    for (const p of results) log(p.reason ? 'KEEP ' + p.pid + ' ' + p.reason : 'Sent SIGTERM to ' + p.pid);
    return results.some(p => p.reason) ? 1 : 0;
  } catch (err) {
    log('ideInfo: ' + err.message);
    return 1;
  }
}

function main(argv) {
  const args = argv.slice(2);
  if (args.includes('-h') || args.includes('--help') || args.includes('-help')) {
    process.stdout.write(`${USAGE}\n`);
    return 0;
  }
  if (args.includes('--kill') || args.includes('--dry-run')) return cleanup(args);
  const ctx = { windowsTable: null, windowsTableLoaded: false, sessions: new Map(), snap: procSnapshot() };
  const verbose = args.length === 1 && args[0] === '--verbose';
  if (!args.length || verbose) {
    ensureWindowsTable(ctx);
    process.stdout.write(`${memoryReport(memoryRows(ctx), verbose)}\n`);
    if (!ctx.windowsTable) {
      process.stderr.write(
        'ideInfo: warning: Windows process table unavailable (powershell.exe failed or timed out); IDE attribution falls back to command-line markers\n',
      );
    }
    return 0;
  }
  const badOption = args.find((a) => a.startsWith('-'));
  if (badOption) {
    process.stderr.write(`Unknown option: ${badOption}\n${USAGE}\n`);
    return 2;
  }
  const lines = [];
  for (const arg of args) {
    const label = LABEL_BY_LOWER.get(arg.toLowerCase());
    if (label) {
      const rows = labelReport(label, ctx);
      if (rows.length) lines.push(...rows);
      else lines.push(noMatchMessage(label, ctx));
      continue;
    }
    const pid = /^\d+$/.test(arg) ? Number(arg) : null;
    const owner = pid !== null && pid > 0 ? resolveOwner(pid, ctx.snap, ctx) : 'Unknown';
    lines.push(`${arg}\t${owner}`);
  }
  if (lines.length) process.stdout.write(`${lines.join('\n')}\n`);
  return 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) process.exitCode = main(process.argv);
