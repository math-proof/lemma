#!/usr/bin/env node
/**
 * uncIoCheck.js — the one-command UNC read/write test for a Windows IDE agent whose own
 * Read and Edit tools must reach this WSL repository.
 * Usage: node scripts/uncIoCheck.js
 *
 * Where to run it: inside WSL, from the repo root. A Windows-side `node` has no `wslpath`
 * and cannot resolve the Linux repo path, so it fails by design at step 1 (exit 1,
 * "cannot derive a UNC prefix"). The equivalent Windows entry point is
 *   wsl -d <distro> -e node scripts/uncIoCheck.js
 * e.g. `wsl -d Ubuntu-22.04 -e node scripts/uncIoCheck.js` from a PowerShell whose cwd is
 * the repo; pass the script's absolute Linux path when the cwd maps elsewhere.
 *
 * What this script verifies for you (a script can do these):
 *   1. The UNC prefix, derived from the live environment — `wslpath -w` on the repo root
 *      (the directory above `scripts/`), falling back to `\\wsl.localhost\<WSL_DISTRO_NAME>`
 *      — so no distro name is hardcoded and no path is built by hand.
 *   2. That the repository is readable and writable from the WSL side: it reads AGENTS.md,
 *      creates `tmp/scripts_work/unc.roundtrip.<UTC stamp>.<pid>.<hex>.txt` holding
 *      "hello", replaces it with "world", reads it back, then deletes only the file this
 *      run created. The name is opened with O_EXCL, so an existing file is never
 *      clobbered and re-running is safe. Nothing is left behind.
 *   3. One PASS/FAIL line per step, then a summary line with the process exit code.
 *
 * What it prints for you but cannot do itself (only the agent's native tools can):
 *   The exact UNC paths to paste into your own Read and Edit tools —
 *   `\\wsl.localhost\<distro>\<repo>\AGENTS.md` for Read, and a fresh
 *   `\\wsl.localhost\<distro>\<repo>\tmp\scripts_work\manual.<stamp>.<hex>.txt` for Edit
 *   (create it with "hello", replace it with "world", read it back, delete it). Opening
 *   those paths is the one leg a script cannot exercise on the agent's behalf: the script
 *   runs inside WSL, so it proves the paths resolve from Linux, while the Windows-side
 *   Read and Edit tools are yours alone to test.
 *
 * Options: -h, --help   print the help text and exit.
 * Exit codes: 0 every step passed; 1 a step failed; 2 usage error.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { randomBytes } from 'node:crypto';

const USAGE = [
  'Usage: node scripts/uncIoCheck.js',
  '',
  'Replaces the manual UNC read/write test in the root AGENTS.md.',
  'Runs the round trip from inside WSL and prints PASS/FAIL per step:',
  '  read AGENTS.md, create a scratch file with "hello", replace it with "world",',
  'read it back, delete only the file this run created.',
  '',
  'Then prints the UNC paths to paste into a Windows agent\'s own Read/Edit tools.',
  'That leg cannot be exercised from here: only the agent\'s native tools can open them.',
  '',
  'The UNC prefix is derived from the live environment (`wslpath -w` on the repo root,',
  'falling back to WSL_DISTRO_NAME), so no distro name is hardcoded.',
  'Scratch file: tmp/scripts_work/unc.roundtrip.<UTC stamp>.<pid>.<hex>.txt, created with',
  'O_EXCL so an existing file is never clobbered; safe to re-run.',
  'Options: -h, --help   show this help and exit',
  'Exit codes: 0 every step passed; 1 a step failed; 2 usage error.',
].join('\n');

const REPO = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const READ_TARGET_REL = 'AGENTS.md';
const SCRATCH_DIR_REL = 'tmp/scripts_work';
const HELLO = 'hello';
const WORLD = 'world';
const NAME_WIDTH = 21;
const STEP_NAMES = [
  'derive UNC prefix',
  'read AGENTS.md',
  'create scratch file',
  'write "hello"',
  `replace with "${WORLD}"`,
  'read back',
  'delete scratch file',
];

// ---------- environment derivation ----------

/** Compact UTC stamp, safe in a file name: 20270101T072000Z */
function compactStamp(date = new Date()) {
  return date.toISOString().replace(/[-:]/g, '').replace(/\.\d{3}Z$/, 'Z');
}

function shortHex(bytes = 3) {
  return randomBytes(bytes).toString('hex');
}

function errText(err) {
  return (err && err.message) || String(err);
}

function isUnc(value) {
  return typeof value === 'string' && /^\\\\[^\\]+\\[^\\]+\\/.test(value);
}

/** Windows path of a Linux path via wslpath, or null when wslpath is missing/fails. */
function wslpathWindows(linuxPath) {
  const res = spawnSync('wslpath', ['-w', linuxPath], { encoding: 'utf8' });
  if (res.error || res.status !== 0 || !res.stdout) return null;
  return res.stdout.trim().replace(/\\+$/, '');
}

/** Distro name as Windows registers it, without asking the caller to know it. */
function distroName(unc) {
  if (unc) {
    const parts = unc.split('\\').filter(Boolean);
    if (parts.length >= 2) return parts[1];
  }
  if (process.env.WSL_DISTRO_NAME) return process.env.WSL_DISTRO_NAME;
  try {
    const rel = fs.readFileSync('/etc/os-release', 'utf8');
    const id = (/^ID="?([^"\n]+)"?/m.exec(rel) || [])[1];
    const ver = (/^VERSION_ID="?([^"\n]+)"?/m.exec(rel) || [])[1];
    if (id && ver) return `${id}-${ver}`;
  } catch {
    /* not WSL or no os-release: nothing to add */
  }
  return null;
}

/** UNC path of a repo-relative Linux path, e.g. AGENTS.md -> \\wsl.localhost\<distro>\...\AGENTS.md */
function uncOf(uncPrefix, relPath) {
  return `${uncPrefix}\\${relPath.split('/').join('\\')}`;
}

// ---------- round-trip steps ----------

function stepDeriveUnc(ctx) {
  const fromWslpath = wslpathWindows(REPO);
  const winRepo = REPO.replace(/\//g, '\\');
  let unc = fromWslpath;
  let source = 'wslpath -w';
  if (unc && /^[A-Za-z]:\\/.test(unc)) {
    throw new Error(`repo is not on the WSL filesystem (${REPO} -> ${unc}); UNC paths need a Linux path`);
  }
  if (!isUnc(unc)) {
    const distro = distroName(null);
    if (!distro) {
      throw new Error('cannot derive a UNC prefix: no usable wslpath output and no WSL_DISTRO_NAME (run inside WSL)');
    }
    unc = `\\\\wsl.localhost\\${distro}${winRepo}`;
    source = `WSL_DISTRO_NAME=${distro}`;
  }
  if (!unc.endsWith(winRepo)) {
    throw new Error(`UNC prefix ${unc} does not point at ${winRepo}`);
  }
  ctx.unc = unc;
  ctx.distro = distroName(unc);
  return `${unc}  (via ${source})`;
}

function stepReadAgents(ctx) {
  const abs = path.join(REPO, READ_TARGET_REL);
  const text = fs.readFileSync(abs, 'utf8');
  if (!text.trim()) throw new Error(`${READ_TARGET_REL} is empty`);
  const lines = text.split('\n').length;
  ctx.agentsBytes = Buffer.byteLength(text, 'utf8');
  return `${READ_TARGET_REL} ${ctx.agentsBytes} bytes, ${lines} lines`;
}

function stepCreate(ctx) {
  const dir = path.join(REPO, SCRATCH_DIR_REL);
  fs.mkdirSync(dir, { recursive: true });
  ctx.scratchRel = `${SCRATCH_DIR_REL}/unc.roundtrip.${compactStamp()}.${process.pid}.${shortHex()}.txt`;
  const abs = path.join(REPO, ctx.scratchRel);
  // O_EXCL: a name collision fails instead of overwriting somebody else's file
  fs.closeSync(fs.openSync(abs, 'wx'));
  ctx.createdPath = abs;
  return `${ctx.scratchRel}  (exclusive create, 0 bytes)`;
}

function requireCreated(ctx) {
  if (!ctx.createdPath) throw new Error('no scratch file was created');
  return ctx.createdPath;
}

function stepWriteHello(ctx) {
  const abs = requireCreated(ctx);
  fs.writeFileSync(abs, HELLO);
  const size = fs.statSync(abs).size;
  if (size !== HELLO.length) throw new Error(`wrote ${size} bytes, expected ${HELLO.length}`);
  return `${HELLO.length} bytes written`;
}

function stepReplace(ctx) {
  const abs = requireCreated(ctx);
  const before = fs.readFileSync(abs, 'utf8');
  if (before !== HELLO) throw new Error(`expected "${HELLO}" before replacing, found "${before}"`);
  fs.writeFileSync(abs, before.replace(HELLO, WORLD));
  const size = fs.statSync(abs).size;
  if (size !== WORLD.length) throw new Error(`wrote ${size} bytes, expected ${WORLD.length}`);
  return `"${HELLO}" -> "${WORLD}", ${WORLD.length} bytes`;
}

function stepReadBack(ctx) {
  const abs = requireCreated(ctx);
  const text = fs.readFileSync(abs, 'utf8');
  if (text !== WORLD) throw new Error(`read back "${text}", expected "${WORLD}"`);
  return `"${text}" confirmed`;
}

/** Remove the file this run created; report skipped when creation never happened. */
function cleanup(ctx) {
  const abs = ctx.createdPath;
  const name = STEP_NAMES[6];
  if (!abs) return { ok: null, name, detail: 'nothing created, nothing to delete' };
  const tmpRoot = path.join(REPO, 'tmp') + path.sep;
  if (!abs.startsWith(tmpRoot)) {
    return { ok: false, name, detail: `refusing to delete outside tmp/: ${abs}` };
  }
  try {
    fs.rmSync(abs, { force: true });
  } catch (err) {
    return { ok: false, name, detail: `delete failed: ${errText(err)}` };
  }
  if (fs.existsSync(abs)) return { ok: false, name, detail: `${ctx.scratchRel} still present` };
  return { ok: true, name, detail: `${ctx.scratchRel} removed (only this file)` };
}

// ---------- CLI ----------

function render(ctx, results, exitCode) {
  const lines = [];
  lines.push(`uncIoCheck: repo=${REPO} distro=${ctx.distro || 'unknown'}`);
  lines.push('uncIoCheck: WSL-side round trip; the UNC leg below is exercised by the agent itself');
  const total = results.length;
  results.forEach((r, i) => {
    const status = r.ok === true ? 'PASS' : r.ok === false ? 'FAIL' : 'SKIP';
    lines.push(`[${i + 1}/${total}] ${status}  ${r.name.padEnd(NAME_WIDTH)} ${r.detail}`);
  });
  lines.push('');
  if (ctx.unc) {
    const manualRel = `${SCRATCH_DIR_REL}/manual.${compactStamp()}.${shortHex()}.txt`;
    lines.push('Paste these into your native Read/Edit tools (Windows side, cannot be tested from here):');
    lines.push(`  read    ${uncOf(ctx.unc, READ_TARGET_REL)}`);
    lines.push(`  create  ${uncOf(ctx.unc, manualRel)}`);
    lines.push(`  then    write ${HELLO}, replace it with ${WORLD}, read it back, delete only that file`);
  } else {
    lines.push('No UNC paths printed: the prefix could not be derived, so only WSL-side steps ran.');
  }
  const failed = results.filter((r) => r.ok === false).length;
  lines.push('');
  lines.push(
    failed === 0
      ? `result: ${total}/${total} steps passed, exit 0`
      : `result: ${failed} of ${total} steps failed, exit ${exitCode}`,
  );
  return lines.join('\n');
}

function main(argv) {
  const args = argv.slice(2);
  if (args.includes('-h') || args.includes('--help') || args.includes('-help')) {
    process.stdout.write(`${USAGE}\n`);
    return 0;
  }
  const badOption = args.find((a) => a.startsWith('-'));
  if (badOption) {
    process.stderr.write(`Unknown option: ${badOption}\n${USAGE}\n`);
    return 2;
  }

  const ctx = { unc: null, distro: null, scratchRel: null, createdPath: null, agentsBytes: 0 };
  const steps = [stepDeriveUnc, stepReadAgents, stepCreate, stepWriteHello, stepReplace, stepReadBack];
  const results = [];
  let aborted = false;
  let exitCode = 0;
  try {
    steps.forEach((run, i) => {
      if (aborted) {
        results.push({ ok: null, name: STEP_NAMES[i], detail: 'skipped after an earlier failure' });
        return;
      }
      try {
        results.push({ ok: true, name: STEP_NAMES[i], detail: run(ctx) });
      } catch (err) {
        results.push({ ok: false, name: STEP_NAMES[i], detail: errText(err) });
        aborted = true;
        exitCode = 1;
      }
    });
  } finally {
    const removed = cleanup(ctx);
    results.push(removed);
    if (removed.ok === false) exitCode = 1;
  }

  process.stdout.write(`${render(ctx, results, exitCode)}\n`);
  return exitCode;
}

process.exitCode = main(process.argv);
