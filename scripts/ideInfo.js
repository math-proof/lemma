#!/usr/bin/env node
/**
 * ideInfo.js — report which coding IDE launched a given WSL process.
 * Usage: node scripts/ideInfo.js <pid> [pid...]
 */
import fs from 'node:fs';
import { spawnSync } from 'node:child_process';

const USAGE = [
  'Usage: node scripts/ideInfo.js <pid> [pid...]',
  '       node scripts/ideInfo.js <label>        (Trae|Qoder|CodeBuddy|Codex|Cursor|GrokBot|Unknown)',
  '',
  'Output: one line per PID: "pid<TAB>owner"',
  '        owner ∈ Trae | Qoder | CodeBuddy | Codex | Cursor | GrokBot | Unknown',
  '        label mode: one line per PID owned by that label, "pid<TAB>pssMiB", heaviest first',
  '                    (label match is case-insensitive; no match prints "No PIDs owned by <label>")',
  'Options: -h, --help   show this help and exit',
  'Default (no arguments): print the per-IDE memory table "owner<TAB>procs<TAB>pssMiB"',
  '  Memory is PSS (sum of Pss from /proc/<pid>/smaps_rollup; shared pages are apportioned, not double counted)',
  '  Fallback 1: kernel threads have no Pss line in smaps_rollup, so VmRSS is used (value is ~0)',
  '  Fallback 2: processes whose smaps_rollup cannot be read (owned by another user) use VmRSS (overcounts shared pages)',
  '',
  'Decision flow:',
  '  1. Walk PPid from /proc/<pid>/status upward, recording name and cmdline at each level.',
  '  2. Reaching /init (the WSL-side init) means the launcher is a Windows process: convert',
  '     /proc/stat btime plus /proc/<pid>/stat starttime into a UTC wall clock, pick the wsl.exe',
  '     whose creation time is closest and whose command line names the same distro, then follow',
  '     its parent chain to the IDE executable.',
  '  3. If the Windows side yields nothing (including PowerShell timeout/failure), fall back to',
  '     Linux command-line markers such as .codebuddy/shell-snapshots and .trae-cn-server.',
  '',
  'Exit codes: 0 normal (including Unknown and invalid PIDs); 2 usage error.',
].join('\n');

const CLK_TCK = 100;                  // typical Linux USER_HZ; unit of starttime in /proc/<pid>/stat
const PS_TIMEOUT_MS = 10000;          // timeout for the PowerShell call
const WSL_TIME_TOLERANCE_MS = 120000; // max gap between wsl.exe start and the session root process start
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
  for (const [needle, owner] of MARKERS) {
    for (const node of chain) if (node.cmd.toLowerCase().includes(needle)) return owner;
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
    rssKb: rssMatch ? Number(rssMatch[1]) : 0,
  };
}

/**
 * PSS of a process: smaps_rollup "Pss" apportions shared pages instead of counting them
 * once per process like VmRSS does. Falls back to VmRSS when smaps_rollup has no Pss line
 * (kernel threads) or cannot be read (processes of other users).
 */
function procMemoryKb(pid, rssKb) {
  try {
    const m = /^Pss:\s*(\d+)\s*kB/m.exec(fs.readFileSync(`/proc/${pid}/smaps_rollup`, 'utf8'));
    if (m) return { kb: Number(m[1]), pss: true };
  } catch {
    /* denied (other user) or already gone: use VmRSS */
  }
  return { kb: rssKb, pss: false };
}

/** Whether this is the WSL-side init (/init) node — anything above it is a Windows process. */
function isWslInit(info) {
  return /(^|\/)init$/.test(info.cmd.split(' ')[0] || '');
}

/** Return the ancestor chain from pid up to the boundary (boundary node included); boundary = /init, pid 1, or unreadable. */
function ancestry(pid) {
  const chain = [];
  const seen = new Set();
  let cur = pid;
  while (cur > 0 && chain.length < 64 && !seen.has(cur)) {
    seen.add(cur);
    const info = procInfo(cur);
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

/** Match tokens for the current distro, e.g. ubuntu-22.04 / 22.04. */
function distroTokens() {
  const tokens = new Set();
  const add = (s) => {
    if (s) tokens.add(String(s).toLowerCase());
  };
  add(process.env.WSL_DISTRO_NAME);
  try {
    const rel = fs.readFileSync('/etc/os-release', 'utf8');
    const id = (/^ID="?([^"\n]+)"?/m.exec(rel) || [])[1];
    const ver = (/^VERSION_ID="?([^"\n]+)"?/m.exec(rel) || [])[1];
    if (id && ver) {
      add(`${id}-${ver}`);
      add(`${id} ${ver}`);
    }
    if (ver) add(ver);
  } catch {
    /* not WSL or no os-release: degrade to WSL_DISTRO_NAME only */
  }
  return [...tokens];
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
    cur = byPid.get(Number(cur.ParentProcessId));
  }
  return 'Unknown';
}

/**
 * @param {number} startMs UTC wall-clock start of the target process (or of its session root)
 * @param {string[]} tokens distro match tokens
 * @param {object[]|null} table Windows process table
 */
function ownerFromWindows(startMs, tokens, table) {
  if (!table || !table.length || !Number.isFinite(startMs)) return 'Unknown';
  const byPid = new Map();
  for (const p of table) byPid.set(Number(p.ProcessId), p);

  let candidates = table.filter((p) => /^wsl\.exe$/i.test(String(p.Name || '')));
  if (!candidates.length) return 'Unknown';
  // keep only the outermost one: wsl.exe itself spawns another wsl.exe child
  const outermost = candidates.filter((p) => {
    const parent = byPid.get(Number(p.ParentProcessId));
    return !parent || !/^(wsl\.exe|wslhost\.exe)$/i.test(String(parent.Name || ''));
  });
  if (outermost.length) candidates = outermost;

  const scored = [];
  for (const p of candidates) {
    const created = creationMs(p.CreationDate);
    if (!Number.isFinite(created)) continue;
    const delta = Math.abs(created - startMs);
    if (delta > WSL_TIME_TOLERANCE_MS) continue;
    scored.push({ proc: p, delta });
  }
  if (!scored.length) return 'Unknown';
  // among close-in-time candidates prefer one whose command line names this distro
  // (a wsl.exe without -d uses the default distro and is kept as well)
  const sameDistro = scored.filter((s) => {
    const cl = String(s.proc.CommandLine || '').toLowerCase();
    return tokens.some((t) => cl.includes(t));
  });
  const pool = sameDistro.length ? sameDistro : scored;
  pool.sort((a, b) => a.delta - b.delta);
  return ownerFromWindowsAncestry(pool[0].proc, byPid);
}

// ---------- per-PID decision ----------

/** Fetch the Windows process table once per run; a null table means attribution is degraded. */
function ensureWindowsTable(ctx) {
  if (ctx.windowsTableLoaded) return;
  ctx.windowsTable = windowsProcessTable();
  ctx.windowsTableLoaded = true;
  ctx.distroTokens = distroTokens();
}

/** Decide the owner from a descendant->ancestor chain (chain[0] is the target PID). */
function ownerFromChain(chain, ctx) {
  if (!chain.length) return 'Unknown';

  const reachedInit = isWslInit(chain[chain.length - 1]);
  let owner = 'Unknown';
  if (reachedInit) {
    // session root = direct child of /init; it starts at about the same instant as wsl.exe
    const rootNode = chain.length >= 2 ? chain[chain.length - 2] : null;
    const btime = bootTimeSec();
    let ticks = rootNode ? procStartTicks(rootNode.pid) : null;
    if (ticks == null) ticks = procStartTicks(chain[0].pid);
    const startMs = btime != null && ticks != null ? btime * 1000 + (ticks * 1000) / CLK_TCK : NaN;
    ensureWindowsTable(ctx);
    owner = ownerFromWindows(startMs, ctx.distroTokens, ctx.windowsTable);
  }
  if (owner === 'Unknown') owner = ownerOfMarkers(chain);
  return owner;
}

function ownerOfPid(pid, ctx) {
  return ownerFromChain(ancestry(pid), ctx);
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

/**
 * Resolve the owner of one PID against a /proc snapshot, memoising results for
 * every PID visited on the way up (ancestors share the launcher of their descendants).
 */
function resolveOwner(pid, snap, memo, ctx) {
  if (memo.has(pid)) return memo.get(pid);
  const path = [];
  let cur = pid;
  let owner = null;
  while (cur > 0 && path.length < 64) {
    if (memo.has(cur)) {
      owner = memo.get(cur);
      break;
    }
    const info = snap.get(cur);
    if (!info) break;
    path.push(cur);
    if (isWslInit(info) || cur === 1) break;
    cur = info.ppid;
  }
  if (owner === null) owner = ownerFromChain(path.map((p) => snap.get(p)), ctx);
  for (const p of path) memo.set(p, owner);
  return owner;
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

function memoryReport(ctx) {
  const snap = procSnapshot();
  const memo = new Map();
  const stats = new Map(ORDER.map((owner) => [owner, { procs: 0, pssKb: 0 }]));
  for (const [pid, info] of snap) {
    const owner = resolveOwner(pid, snap, memo, ctx);
    const row = stats.get(owner) || stats.get('Unknown');
    row.procs += 1;
    row.pssKb += procMemoryKb(pid, info.rssKb || 0).kb;
  }
  const lines = ['owner\tprocs\tpssMiB'];
  for (const owner of ORDER) {
    const row = stats.get(owner);
    lines.push(`${owner}\t${row.procs}\t${(row.pssKb / 1024).toFixed(1)}`);
  }
  return lines.join('\n');
}

/** Every PID owned by one label, each with its PSS memory, heaviest first. */
function labelReport(label, ctx) {
  ensureWindowsTable(ctx);
  const snap = procSnapshot();
  const memo = new Map();
  const rows = [];
  for (const [pid, info] of snap) {
    if (resolveOwner(pid, snap, memo, ctx) !== label) continue;
    rows.push({ pid, pssKb: procMemoryKb(pid, info.rssKb || 0).kb });
  }
  rows.sort((a, b) => b.pssKb - a.pssKb || a.pid - b.pid);
  return rows.map((r) => `${r.pid}\t${(r.pssKb / 1024).toFixed(1)}`);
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

function main(argv) {
  const args = argv.slice(2);
  if (args.includes('-h') || args.includes('--help') || args.includes('-help')) {
    process.stdout.write(`${USAGE}\n`);
    return 0;
  }
  const ctx = { windowsTable: null, windowsTableLoaded: false, distroTokens: [] };
  if (!args.length) {
    ensureWindowsTable(ctx);
    process.stdout.write(`${memoryReport(ctx)}\n`);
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
    const owner = pid !== null && pid > 0 ? ownerOfPid(pid, ctx) : 'Unknown';
    lines.push(`${arg}\t${owner}`);
  }
  if (lines.length) process.stdout.write(`${lines.join('\n')}\n`);
  return 0;
}

process.exitCode = main(process.argv);
