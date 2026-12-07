#!/usr/bin/env node
/**
 * Lean AST / echo regression test over the Random lemma corpus.
 *
 * For every non-echo *.lean under <root>/<dir> (default: Lemma/Random):
 *   1. JS parse + "Echo line assertion" internal-error check (fast, no `lake`).
 *      This is the default and the only phase that runs: it needs no
 *      CPU/memory heavy Lean compilation.
 *   2. "Compile itself" (opt-in, `--build`): does the source compile with Lean?
 *        - default: one batched `lake build` of the whole `Lemma` lib
 *          (lake parallelizes internally); files with an `error` diagnostic
 *          on their own path are treated as not compiling themselves.
 *        - `--no-build`: per-file `lake env lean <source>`.
 *      Files that do not compile themselves are SKIPPED for checks 1/3 metrics.
 *   3. "*.echo.lean compiles correctly" (opt-in, `--echo`): render the echo
 *      source to a temp file (under tmp/lean-regression-echo/, never touching
 *      tracked *.echo.lean) and compile it with `lake env lean`.
 *
 * Prints a pass-rate report and writes optional JSON (--out / --json).
 *
 * A regression may only score sources that compile. Before a JS line-assertion /
 * internal-error / echo-compile failure is reported, its module target is built
 * with `lake build` (preferred, so stale oleans cannot fake a result; `lake env
 * lean` is the fallback). Non-compiling sources are not parser failures: they are
 * removed from `tested`, recorded in `inputFailures` (routed to the owner from the
 * nearest AGENTS.md) and printed in their own section.
 *
 * Exit codes: 0 = all tested sources passed; 1 = parser failures among compiling
 * sources; 2 = fatal error; 3 = only non-compiling inputs (no parser failures),
 * still non-zero so the owning agent repairs them.
 */
import fs from 'fs';
import path from 'path';
import { spawn } from 'child_process';
import { fileURLToPath } from 'url';

import '../../client/js/py.js';
import { compile, LeanModule } from '../../server/parser/lean.js';
import {
  prepareEchoSource,
  get_lake_path,
  get_lean_env,
  spawnLakeLean,
} from '../../server/lean/echo2vue.js';
import { REPO_ROOT } from '../../server/lean/modulePath.js';

const DEFAULT_DIR = 'Lemma/Random';
const TMP_ECHO_ROOT = 'tmp/lean-regression-echo';

const LEAN_ECHO_ARGS = [
  'env',
  'lean',
  '-Dlinter.unusedTactic=false',
  '-Dlinter.dupNamespace=false',
  '-Ddiagnostics.threshold=1000',
  '-DmaxHeartbeats=4000000',
];

const DIAG_RE = /^(.+\.lean):(\d+):(\d+): (error|warning|info)(?:\([^)]*\))?: (.+)$/;

function parseArgs(argv) {
  const args = {
    root: REPO_ROOT,
    dir: DEFAULT_DIR,
    limit: 0,
    concurrency: 8,
    json: false,
    // Lean compilation is opt-in: it is CPU/memory heavy, so the default run
    // only does the JS parse + line-assertion phase.
    build: false,
    perFile: false,
    echo: false,
    lineAssertion: true,
    out: null,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const next = () => argv[++i];
    switch (a) {
      case '--root': args.root = path.resolve(next()); break;
      case '--dir': args.dir = next(); break;
      case '--limit': args.limit = parseInt(next(), 10) || 0; break;
      case '--concurrency':
      case '-j': args.concurrency = parseInt(next(), 10) || 8; break;
      case '--json': args.json = true; break;
      case '--build': args.build = true; break;
      case '--no-build': args.build = true; args.perFile = true; break;
      case '--echo': args.echo = true; break;
      case '--no-echo': args.echo = false; break;
      case '--no-line-assertion': args.lineAssertion = false; break;
      case '--out': args.out = next(); break;
      case '--help':
      case '-h':
        printHelp();
        process.exit(0);
        break;
      default:
        if (a.startsWith('--')) { console.error(`Unknown option: ${a}`); process.exit(2); }
    }
  }
  // Limit mode validates per-file when Lean compilation is requested.
  if (args.limit > 0) args.perFile = true;
  if (args.concurrency < 1) args.concurrency = 1;
  return args;
}

function printHelp() {
  console.log(`Usage: node scripts/lean/regression.js [options]

Options:
  --root DIR          Repo root (default: this repo)
  --dir REL           Directory to scan, relative to root (default: Lemma/Random)
  --limit N           Only test the first N files (fast validation)
  -j, --concurrency N Parallel lake workers (default: 8)
  --build             Compile the original sources with Lean (heavy; off by default)
  --no-build          Compile per file with 'lake env lean' instead of a batched build
  --echo              Also compile the rendered *.echo.lean (heavy; off by default)
  --no-line-assertion Skip the JS line-assertion phase
  --json              Print the report as JSON on stdout
  --out FILE          Also write the JSON report to FILE
  -h, --help          Show this help

Exit codes:
  0  every tested source passed
  1  parser failures among compiling sources
  2  fatal error
  3  only non-compiling inputs (no parser failures); routed to their owner
`);
}

function walkLeanFiles(dir) {
  const out = [];
  let entries;
  try { entries = fs.readdirSync(dir, { withFileTypes: true }); } catch { return out; }
  for (const ent of entries) {
    if (ent.name === '.' || ent.name === '..') continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) out.push(...walkLeanFiles(full));
    else if (ent.isFile() && ent.name.endsWith('.lean') && !ent.name.endsWith('.echo.lean')) {
      out.push(full);
    }
  }
  return out;
}

/** Bounded-concurrency map over an async fn. Results align by index. */
async function mapPool(items, concurrency, fn) {
  const results = new Array(items.length);
  let idx = 0;
  const workers = [];
  const n = Math.max(1, Math.min(concurrency, items.length));
  for (let w = 0; w < n; w++) {
    workers.push((async () => {
      while (true) {
        const i = idx++;
        if (i >= items.length) return;
        results[i] = await fn(items[i], i);
      }
    })());
  }
  await Promise.all(workers);
  return results;
}

/** Phase 1: pure-JS parse + line-assertion internal errors. Also captures codeStr. */
function jsCheck(sourceAbs) {
  const res = {
    jsParseError: null,
    lineAssertionErrors: [],
    otherInternalErrors: [],
    codeStr: null,
  };
  let source;
  try { source = fs.readFileSync(sourceAbs, 'utf8'); }
  catch (e) { res.jsParseError = `read failed: ${e?.message || e}`; return res; }
  let tree;
  try { tree = compile(source); }
  catch (e) { res.jsParseError = `compile threw: ${e?.message || e}`; return res; }
  if (!(tree instanceof LeanModule)) {
    res.jsParseError = 'compile() root is not a LeanModule';
    return res;
  }
  let prepared;
  try { prepared = prepareEchoSource(tree); }
  catch (e) { res.jsParseError = `prepareEchoSource threw: ${e?.message || e}`; return res; }
  res.codeStr = prepared.codeStr || null;
  for (const e of prepared.parserErrors || []) {
    const info = String(e?.info || '');
    if (/Echo line assertion/.test(info)) res.lineAssertionErrors.push(info);
    else res.otherInternalErrors.push(info);
  }
  return res;
}

/** Parse Lean text diagnostics + JSON message lines from lake/lean output. */
function parseLeanDiagnostics(text) {
  const diags = [];
  if (!text) return diags;
  for (const raw of text.split(/\r?\n/)) {
    if (!raw) continue;
    if (raw.charCodeAt(0) === 123 /* '{' */) {
      try {
        const obj = JSON.parse(raw);
        if (obj && typeof obj === 'object' && typeof obj.severity === 'string') {
          diags.push({
            file: obj.file, line: obj.line, col: obj.column,
            severity: obj.severity, info: obj.data ?? obj.message ?? '',
          });
        }
      } catch { /* not a JSON message line */ }
      continue;
    }
    const m = raw.match(DIAG_RE);
    if (m) {
      diags.push({ file: m[1], line: +m[2], col: +m[3], severity: m[4], info: m[6] });
    }
  }
  return diags;
}

function isMissingDepDiagnostic(d) {
  const info = String(d?.info || '');
  return /object file '.*?\.olean' of module \S+ does not exist/.test(info)
    || /dependency \S+ has no \.olean/.test(info)
    || /could not find (?:file|module)/.test(info);
}

/** First actionable Lean error, preferring an import diagnostic over lake noise. */
function firstLeanError(errors) {
  if (!errors || !errors.length) return null;
  return errors.find((e) => /bad import/.test(e)) || errors[0];
}

/** Dotted lake module target for a source file: `Lemma/Random/X.lean` -> `Lemma.Random.X`. */
function lakeTargetFor(abs, root) {
  return path.relative(root, abs).replace(/\\/g, '/').replace(/\.lean$/, '').replace(/\//g, '.');
}

/**
 * Owner from the nearest AGENTS.md walking up from the file (root "Assignment
 * Rule"): the AGENTS.md's folder name, e.g. `Lemma/Random/**` -> "Random".
 * A root-level file (or one without AGENTS.md) has no owner: null.
 */
function ownerOf(abs, root) {
  const rootDir = path.resolve(root);
  let dir = path.dirname(path.resolve(abs));
  while (true) {
    if (fs.existsSync(path.join(dir, 'AGENTS.md'))) {
      return path.resolve(dir) === rootDir ? null : path.basename(dir);
    }
    if (path.resolve(dir) === rootDir) return null;
    const parent = path.dirname(dir);
    if (parent === dir) return null;
    dir = parent;
  }
}

/** Batched `lake build` of the given module targets; streams to bound memory. */
function lakeBuildStream(root, env, lakePath, targets) {
  return new Promise((resolve) => {
    const args = ['build', ...(targets || [])];
    const child = spawn(lakePath, args, { cwd: root, env, windowsHide: true });
    const errorFiles = new Map(); // normalized rel path -> [msgs]
    const tail = [];
    let bytes = 0;
    const pushTail = (s) => { tail.push(s); if (tail.length > 200) tail.shift(); };
    const onData = (chunk) => {
      const text = chunk.toString('utf8');
      bytes += Buffer.byteLength(text);
      for (const line of text.split(/\r?\n/)) {
        if (!line) continue;
        pushTail(line);
        const m = line.match(DIAG_RE);
        if (m && m[4] === 'error') {
          let f;
          try { f = path.relative(root, path.resolve(m[1])).replace(/\\/g, '/'); }
          catch { f = m[1]; }
          if (!errorFiles.has(f)) errorFiles.set(f, []);
          const arr = errorFiles.get(f);
          if (arr.length < 5) arr.push(`${m[1]}:${m[2]}:${m[3]}: ${m[6]}`);
        }
      }
    };
    child.stdout?.setEncoding('utf8'); child.stdout?.on('data', onData);
    child.stderr?.setEncoding('utf8'); child.stderr?.on('data', onData);
    child.on('error', (err) => resolve({ errorFiles, spawnError: String(err.message || err), tail: tail.join('\n'), bytes }));
    child.on('close', (status) => resolve({ errorFiles, status, tail: tail.join('\n'), bytes }));
  });
}

/** Collect one line of lake output into `errors` (deduplicated). */
function collectBuildError(line, errors, seen) {
  const trimmed = line.trim();
  if (!trimmed) return;
  const direct = /^error:\s*(.+)$/.exec(trimmed);
  if (direct) {
    const msg = direct[1].trim();
    if (msg && msg !== 'build failed' && !seen.has(msg)) {
      seen.add(msg);
      errors.push(msg);
    }
    return;
  }
  const m = trimmed.match(DIAG_RE);
  if (m && m[4] === 'error') {
    const msg = `${m[1]}:${m[2]}:${m[3]}: ${m[6]}`;
    if (!seen.has(msg)) {
      seen.add(msg);
      errors.push(msg);
    }
  }
}

/**
 * Build one module target with `lake build <Module.Name>`. This is preferred
 * over `lake env lean` because it rebuilds dependencies, so a stale olean cannot
 * make a broken source look compilable. Returns `{ ok, errors, spawnError }`.
 */
function lakeBuildOne(abs, root, env, lakePath) {
  const target = lakeTargetFor(abs, root);
  return new Promise((resolve) => {
    const child = spawn(lakePath, ['build', target], { cwd: root, env, windowsHide: true });
    const errors = [];
    const seen = new Set();
    let pending = '';
    let settled = false;
    const consume = (line) => collectBuildError(line, errors, seen);
    const onData = (chunk) => {
      pending += chunk.toString('utf8');
      const parts = pending.split(/\r?\n/);
      pending = parts.pop();
      for (const line of parts) consume(line);
    };
    child.stdout?.on('data', onData);
    child.stderr?.on('data', onData);
    const finish = (status, spawnError) => {
      if (settled) return;
      settled = true;
      if (pending) consume(pending);
      resolve({ ok: !spawnError && status === 0, errors, spawnError: spawnError || null });
    };
    child.on('error', (err) => finish(undefined, String(err?.message || err)));
    child.on('close', (status) => finish(status, null));
  });
}

/** Per-file source compile (fallback used in --limit / --no-build mode). */
async function sourceCompilePerFile(sourceAbs, root, env, lakePath) {
  const r = await spawnLakeLean(lakePath, ['env', 'lean', sourceAbs], { cwd: root, env });
  const text = `${r.stdout || ''}\n${r.stderr || ''}`;
  const errors = parseLeanDiagnostics(text).filter((d) => d.severity === 'error');
  return errors.map((d) => `${d.file}:${d.line}:${d.col}: ${d.info}`);
}

/** Phase 3: write rendered echo source to tmp and compile it. */
async function echoCompile(sourceAbs, codeStr, root, env, lakePath) {
  const rel = path.relative(root, sourceAbs);
  const tmpDir = path.join(root, TMP_ECHO_ROOT, path.dirname(rel));
  fs.mkdirSync(tmpDir, { recursive: true });
  const base = path.basename(sourceAbs, '.lean');
  const tmpEcho = path.join(tmpDir, `${base}.echo.lean`);
  fs.writeFileSync(tmpEcho, codeStr, 'utf8');
  const r = await spawnLakeLean(lakePath, [...LEAN_ECHO_ARGS, tmpEcho], { cwd: root, env });
  const text = `${r.stdout || ''}\n${r.stderr || ''}`;
  const errors = parseLeanDiagnostics(text).filter((d) => d.severity === 'error');
  return { tmpEcho, errors };
}

function aggregate(results, sourceErrors, echoResults, args, root) {
  const summary = {
    total: results.length,
    parseSkipped: 0,
    sourceSkipped: 0,
    depSkipped: 0,
    inputFailures: 0,
    tested: 0,
    lineAssertionPassed: 0,
    lineAssertionFailed: 0,
    otherInternalErrorFiles: 0,
    echoCompilePassed: 0,
    echoCompileFailed: 0,
    overallPassed: 0,
    failures: 0,
  };
  const failures = [];
  const skipped = [];
  const inputFailures = [];
  for (const r of results) {
    const rel = r.rel;
    const js = r.js || {};
    if (js.jsParseError && js.jsParseError !== 'skipped') {
      summary.parseSkipped++;
      skipped.push({ rel, reason: 'js-parse', detail: js.jsParseError });
      continue;
    }
    // A non-compiling source is never scored against the parser; it is an input
    // failure routed to the owner of the file's folder.
    if (sourceErrors.has(rel)) {
      const errors = sourceErrors.get(rel) || [];
      summary.sourceSkipped++;
      summary.inputFailures++;
      skipped.push({ rel, reason: 'source-not-compiling', detail: firstLeanError(errors) || 'source does not compile' });
      inputFailures.push({ rel, owner: ownerOf(r.abs, root), errors });
      continue;
    }
    const echo = echoResults.get(rel);
    if (echo && echo.depMissing && echo.errors.length === 0) {
      summary.depSkipped++;
      skipped.push({ rel, reason: 'missing-dep', detail: 'dependency olean missing after build' });
      continue;
    }
    summary.tested++;
    const lineFail = (js.lineAssertionErrors?.length || 0) > 0;
    const internalFail = (js.otherInternalErrors?.length || 0) > 0;
    if (js.otherInternalErrors?.length) summary.otherInternalErrorFiles++;
    const echoFail = !!(echo && echo.errors.length > 0);
    const overallOk = !lineFail && !internalFail && !echoFail;
    if (lineFail) summary.lineAssertionFailed++; else summary.lineAssertionPassed++;
    if (echoFail) summary.echoCompileFailed++; else summary.echoCompilePassed++;
    if (overallOk) summary.overallPassed++;
    else {
      summary.failures++;
      const reasons = [];
      if (lineFail) reasons.push(`line-assertion: ${js.lineAssertionErrors[0].split('\n')[0].slice(0, 160)}`);
      if (internalFail) reasons.push(`internal: ${js.otherInternalErrors[0].split('\n')[0].slice(0, 160)}`);
      if (echoFail) reasons.push(`echo-compile: ${echo.errors[0].slice(0, 160)}`);
      failures.push({ rel, reasons });
    }
  }
  return {
    dir: args.dir,
    root,
    options: {
      limit: args.limit,
      concurrency: args.concurrency,
      build: args.build,
      perFile: args.perFile,
      echo: args.echo,
      lineAssertion: args.lineAssertion,
    },
    summary,
    failures,
    inputFailures,
    skipped,
  };
}

function pct(n, d) { return d > 0 ? `${((n / d) * 100).toFixed(1)}%` : 'n/a'; }

function printReport(report) {
  const s = report.summary;
  const lines = [];
  lines.push('');
  lines.push('=== Lean regression report ===');
  lines.push(`scanned:  ${report.dir}  (root: ${report.root})`);
  lines.push(`files:    ${s.total}`);
  lines.push(`  parse skipped:  ${s.parseSkipped}  (JS compile failed)`);
  lines.push(`  source skipped: ${s.sourceSkipped}  (does not compile itself)`);
  lines.push(`  dep skipped:    ${s.depSkipped}  (missing dependency olean)`);
  lines.push(`  tested:         ${s.tested}`);
  if (report.inputFailures.length) {
    lines.push(`  input failures: ${report.inputFailures.length}  (non-compiling source; see below)`);
  }
  lines.push('');
  if (report.options.lineAssertion) {
    lines.push(`line assertion ("Echo line assertion" internal errors):`);
    lines.push(`  passed: ${s.lineAssertionPassed}/${s.tested}  (${pct(s.lineAssertionPassed, s.tested)})   failed: ${s.lineAssertionFailed}`);
    lines.push(`  other internal parser errors: ${s.otherInternalErrorFiles} file(s)`);
    lines.push('');
  }
  if (report.options.echo) {
    lines.push(`echo compile (*.echo.lean compiles correctly):`);
    lines.push(`  passed: ${s.echoCompilePassed}/${s.tested}  (${pct(s.echoCompilePassed, s.tested)})   failed: ${s.echoCompileFailed}`);
    lines.push('');
  }
  lines.push(`OVERALL: ${s.overallPassed}/${s.tested} passed  (${pct(s.overallPassed, s.tested)})   failures: ${s.failures}`);
  if (s.failures > 0) {
    lines.push('');
    lines.push(`--- failures (first ${Math.min(50, report.failures.length)} of ${report.failures.length}) ---`);
    for (const f of report.failures.slice(0, 50)) {
      lines.push(`  ${f.rel}`);
      for (const reason of f.reasons) lines.push(`      - ${reason}`);
    }
  }
  if (report.inputFailures.length) {
    lines.push('');
    lines.push(`--- input failures: non-compiling sources (route to owner) ---`);
    for (const f of report.inputFailures) {
      lines.push(`  @${f.owner ?? 'root'}  ${f.rel}`);
      const first = firstLeanError(f.errors);
      lines.push(`      ${first ? String(first).slice(0, 200) : '(no Lean diagnostic captured)'}`);
    }
  }
  if (s.parseSkipped + s.sourceSkipped + s.depSkipped > 0) {
    lines.push('');
    lines.push(`--- skipped (first ${Math.min(30, report.skipped.length)} of ${report.skipped.length}) ---`);
    for (const sk of report.skipped.slice(0, 30)) {
      lines.push(`  [${sk.reason}] ${sk.rel}  ${sk.detail ? '— ' + String(sk.detail).slice(0, 140) : ''}`);
    }
  }
  console.log(lines.join('\n'));
}

async function main() {
  const args = parseArgs(process.argv.slice(2));
  const root = path.resolve(args.root);
  const scanDir = path.resolve(root, args.dir);
  const lakePath = get_lake_path();
  const env = get_lean_env(root);

  let files = walkLeanFiles(scanDir).sort();
  if (args.limit > 0) files = files.slice(0, args.limit);
  const total = files.length;
  if (!total) { console.error(`No .lean files found under ${scanDir}`); process.exit(2); }

  const results = files.map((abs) => ({ abs, rel: path.relative(root, abs) }));

  // Phase 1: JS parse + line assertion (fast, no lake)
  if (args.lineAssertion) {
    process.stderr.write(`[1/3] JS parse + line assertion over ${total} files (j=${Math.min(args.concurrency, 8)})\n`);
    await mapPool(files, Math.min(args.concurrency, 8), (abs, i) => {
      results[i].js = jsCheck(abs);
      if ((i + 1) % 50 === 0 || i + 1 === total) process.stderr.write(`      ${i + 1}/${total}\n`);
    });
  } else {
    for (let i = 0; i < total; i++) {
      results[i].js = { jsParseError: 'skipped', lineAssertionErrors: [], otherInternalErrors: [], codeStr: null };
    }
  }

  // Phase 2: compile-itself gate (opt-in: --build; skipped by default)
  const selfCompileErrors = new Map();
  if (!args.build) {
    process.stderr.write(`[2/3] compile-itself gate: skipped (use --build to enable Lean compilation)\n`);
  } else if (args.perFile) {
    await mapPool(files, args.concurrency, async (abs, i) => {
      const jsError = results[i].js?.jsParseError;
      if (jsError && jsError !== 'skipped') { selfCompileErrors.set(results[i].rel, ['js parse failed']); return; }
      const errs = await sourceCompilePerFile(abs, root, env, lakePath);
      if (errs.length) selfCompileErrors.set(results[i].rel, errs);
      if ((i + 1) % 20 === 0 || i + 1 === total) process.stderr.write(`      source-check ${i + 1}/${total}\n`);
    });
  } else {
    const targets = files.map((f) => lakeTargetFor(f, root));
    process.stderr.write(`      batched 'lake build' of ${targets.length} module targets — may take a while...\n`);
    const t0 = Date.now();
    const lb = await lakeBuildStream(root, env, lakePath, targets);
    process.stderr.write(`      lake build done in ${((Date.now() - t0) / 1000).toFixed(1)}s (status=${lb.status}, ${(lb.bytes || 0)} bytes)\n`);
    if (lb.spawnError) process.stderr.write(`      lake build spawn error: ${lb.spawnError}\n`);
    const ours = new Set(results.map((r) => r.rel.replace(/\\/g, '/')));
    for (const [f, msgs] of lb.errorFiles) {
      if (ours.has(f)) selfCompileErrors.set(f, msgs);
    }
  }

  // Phase 3: echo compile (self-compiling files only)
  const echoResults = new Map();
  if (args.echo) {
    const todo = results.filter((r) => !r.js?.jsParseError && !selfCompileErrors.has(r.rel));
    process.stderr.write(`[3/3] echo compile over ${todo.length} self-compiling files (j=${args.concurrency})\n`);
    let done = 0;
    await mapPool(todo, args.concurrency, async (r) => {
      let codeStr = r.js?.codeStr;
      if (!codeStr) {
        const j = jsCheck(r.abs);
        codeStr = j.codeStr;
        if (!codeStr) {
          echoResults.set(r.rel, { errors: ['no echo source generated'], depMissing: false });
          return;
        }
      }
      const { errors } = await echoCompile(r.abs, codeStr, root, env, lakePath);
      const real = errors.filter((e) => !isMissingDepDiagnostic(e));
      const dep = errors.filter((e) => isMissingDepDiagnostic(e));
      echoResults.set(r.rel, {
        errors: real.map((e) => `${e.file}:${e.line}:${e.col}: ${e.info}`),
        depMissing: dep.length > 0,
      });
      done++;
      if (done % 20 === 0 || done === todo.length) process.stderr.write(`      echo ${done}/${todo.length}\n`);
    });
  }

  // Phase 2.5: a JS / echo failure is only a parser failure when the source
  // compiles. Verify each failure candidate's module target (preferred:
  // `lake build`, which rebuilds deps), falling back to `lake env lean`.
  const sourceErrors = new Map(selfCompileErrors);
  const candidates = results.filter((r) => {
    const js = r.js || {};
    if (js.jsParseError && js.jsParseError !== 'skipped') return false;
    if (sourceErrors.has(r.rel)) return false;
    const lineFail = (js.lineAssertionErrors?.length || 0) > 0;
    const internalFail = (js.otherInternalErrors?.length || 0) > 0;
    const echo = echoResults.get(r.rel);
    const echoFail = !!(echo && echo.errors.length > 0);
    return lineFail || internalFail || echoFail;
  });
  if (candidates.length) {
    process.stderr.write(`[2.5/3] compile-checking ${candidates.length} failure candidate(s)...\n`);
    for (let i = 0; i < candidates.length; i++) {
      const r = candidates[i];
      const built = await lakeBuildOne(r.abs, root, env, lakePath);
      let errors = built.errors;
      let nonCompiling = false;
      if (built.spawnError) {
        errors = await sourceCompilePerFile(r.abs, root, env, lakePath);
        nonCompiling = errors.length > 0;
      } else if (!built.ok) {
        nonCompiling = true;
        if (!errors.length) errors = ['lake build failed'];
      }
      if (nonCompiling) sourceErrors.set(r.rel, errors);
      if ((i + 1) % 5 === 0 || i + 1 === candidates.length) {
        process.stderr.write(`      compile-check ${i + 1}/${candidates.length}\n`);
      }
    }
  }

  const report = aggregate(results, sourceErrors, echoResults, args, root);
  if (args.out) fs.writeFileSync(args.out, JSON.stringify(report, null, 2), 'utf8');
  if (args.json) console.log(JSON.stringify(report, null, 2));
  else printReport(report);

  // Distinguish parser failures from non-compiling inputs; both are non-zero.
  const parserFailures = report.summary.failures;
  const inputFailures = report.inputFailures.length;
  process.exit(parserFailures > 0 ? 1 : inputFailures > 0 ? 3 : 0);
}

main().catch((e) => {
  console.error('[regression] fatal:', e?.stack || e);
  process.exit(2);
});
