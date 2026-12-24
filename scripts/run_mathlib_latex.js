#!/usr/bin/env node
/**
 * Batch-generate LaTeX/JSON (imply) for mathlib theorems whose `imply` column
 * is empty. Queries MySQL for unbuilt theorems, writes a temp .lean file that
 * calls Name.toJson on each, runs `lake env lean` once per batch, parses the
 * JSONL output, and REPLACEs into the mathlib table.
 *
 *   node scripts/run_mathlib_latex.js
 *   node scripts/run_mathlib_latex.js --limit 100
 *   node scripts/run_mathlib_latex.js --batch 200 --concurrency 2
 *   node scripts/run_mathlib_latex.js --dry-run
 *   MYSQL_PWD=xxx USER=Administrator node scripts/run_mathlib_latex.js
 *
 * Each batch takes ~10-20s (5s Lean startup + ~35ms per theorem parsing).
 * For 306k theorems at 200/batch: ~1500 batches × 15s ≈ 6h single-threaded.
 */
import fs from 'fs';
import path from 'path';
import { execFileSync } from 'child_process';
import { fileURLToPath } from 'url';
import mysql from 'mysql2/promise';

const REPO_ROOT = process.cwd();
const BATCH_LEAN = path.join(REPO_ROOT, 'test.mathlib_batch.lean');
const LAKE = path.join(process.env.HOME || '', '.elan', 'bin', 'lake');

const TEXT_COLS = ['type', 'instImplicit', 'strictImplicit', 'implicit', 'default'];
const JSON_COLS = ['given', 'imply'];

function parseArgs(argv) {
  const opts = { limit: Infinity, batch: 200, concurrency: 1, timeout: 600, dryRun: false };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--dry-run') opts.dryRun = true;
    else if (a === '--limit') opts.limit = Number(argv[++i]);
    else if (a === '--batch') opts.batch = Number(argv[++i]);
    else if (a === '--timeout') opts.timeout = Number(argv[++i]);
    else if (a === '--concurrency') opts.concurrency = Math.max(1, Number(argv[++i]) || 1);
    else if (a === '-h' || a === '--help') opts.help = true;
  }
  return opts;
}

async function connectMysql() {
  const host = (process.env.MYSQL_HOST || '127.0.0.1').trim();
  const port = Number(process.env.MYSQL_PORT || 3306);
  const candidates = [];
  if (process.env.MYSQL_PWD != null) {
    candidates.push({
      host, port, database: 'axiom',
      user: process.env.USER || process.env.USERNAME || 'prod',
      password: process.env.MYSQL_PWD,
    });
  }
  candidates.push({ host, port, database: 'axiom', user: 'prod', password: 'prod' });
  candidates.push({ host, port, database: 'axiom', user: 'user', password: 'user' });
  candidates.push({ host, port, database: 'axiom', user: 'Administrator', password: '' });
  let last = null;
  for (const cfg of candidates) {
    try {
      return await mysql.createConnection({ ...cfg, charset: 'utf8mb4' });
    } catch (e) {
      last = e;
    }
  }
  throw last ?? new Error('mysql connect failed');
}

async function listUnbuilt(conn, limit) {
  const sql = `SELECT name FROM mathlib
     WHERE (imply IS NULL OR imply = '{}' OR JSON_LENGTH(imply) = 0
        OR JSON_EXTRACT(imply, '$.latex') IS NULL
        OR JSON_EXTRACT(imply, '$.latex') = ''
        OR JSON_EXTRACT(imply, '$.latex') = 'null')
       AND COALESCE(JSON_EXTRACT(imply, '$.error') = true, false) = false
     ORDER BY RAND()`;
  const query = Number.isFinite(limit) ? `${sql} LIMIT ?` : sql;
  const params = Number.isFinite(limit) ? [limit] : [];
  const [rows] = await conn.query(query, params);
  return rows.map((r) => r.name);
}

function generateBatchLean(names) {
  const namesArr = names.map((n) => JSON.stringify(n)).join(', ');
  return `import Mathlib
import Def.Lean.PrettyPrinter.Json
open Lean Meta
#eval Meta.MetaM.run' do
  let names := [${namesArr}]
  for s in names do
    let name := s.splitOn "." |>.foldl (fun acc n => Name.mkStr acc n) Name.anonymous
    try
      println! s!"{Json.compress (← Name.toJson name)}"
    catch _ =>
      println! s!"{Json.compress (Json.mkObj [("name", s), ("error", true)])}"
`;
}

function runBatch(names, timeoutMs) {
  const code = generateBatchLean(names);
  fs.writeFileSync(BATCH_LEAN, code);

  let output;
  try {
    output = execFileSync(LAKE, ['env', 'lean', '-j', '2', BATCH_LEAN], {
      cwd: REPO_ROOT,
      env: { ...process.env, LEAN_NUM_THREADS: '2' },
      encoding: 'utf8',
      timeout: timeoutMs,
      maxBuffer: 100 * 1024 * 1024,
      stdio: ['pipe', 'pipe', 'pipe'],
    });
  } catch (e) {
    // attach stderr for diagnostics, keep temp file for debugging
    const stderr = e.stderr ? e.stderr.toString() : '';
    const stdout = e.stdout ? e.stdout.toString() : '';
    e.message = `${e.message}\n--- stderr ---\n${stderr}\n--- stdout ---\n${stdout.slice(0, 2000)}\n--- lean file kept at ${BATCH_LEAN}`;
    throw e;
  }

  if (fs.existsSync(BATCH_LEAN)) fs.unlinkSync(BATCH_LEAN);

  const results = [];
  for (const line of output.split('\n')) {
    const trimmed = line.trim();
    if (!trimmed || !trimmed.startsWith('{')) continue;
    try {
      results.push(JSON.parse(trimmed));
    } catch {
      // skip non-JSON lines (warnings, info messages)
    }
  }
  return results;
}

async function updateMathlibRow(conn, json) {
  const name = json.name;
  if (!name) return false;

  const vals = [name];
  for (const col of TEXT_COLS) {
    vals.push(typeof json[col] === 'string' ? json[col] : null);
  }
  // given and imply are JSON columns
  vals.push(json.given != null ? JSON.stringify(json.given) : null);
  vals.push(json.imply != null ? JSON.stringify(json.imply) : '{}');

  await conn.query(
    `REPLACE INTO mathlib
      (name, type, instImplicit, strictImplicit, implicit, \`default\`, given, imply)
     VALUES (?, ?, ?, ?, ?, ?, CAST(? AS JSON), CAST(? AS JSON))`,
    vals,
  );
  return true;
}

/**
 * Persist a theorem whose own lean process panicked or timed out. Keep the
 * stored binder columns and set imply to an error object whose `lean` falls
 * back to the already pretty-printed `type` (renders as raw Lean, no KaTeX).
 * The `error:true` flag excludes it from future unbuilt queries so the loop
 * terminates instead of retrying forever.
 */
async function markErrorRow(conn, name, reason) {
  const [rows] = await conn.query(
    `SELECT type, instImplicit, strictImplicit, implicit, \`default\`, given
     FROM mathlib WHERE name = ?`,
    [name],
  );
  const r = rows[0] ?? {};
  const imply = {
    lean: typeof r.type === 'string' ? r.type : name,
    latex: null,
    error: true,
    reason: String(reason).slice(0, 200),
  };
  const vals = [
    name,
    r.type ?? null,
    r.instImplicit ?? null,
    r.strictImplicit ?? null,
    r.implicit ?? null,
    r.default ?? null,
    r.given != null ? JSON.stringify(r.given) : null,
    JSON.stringify(imply),
  ];
  await conn.query(
    `REPLACE INTO mathlib
      (name, type, instImplicit, strictImplicit, implicit, \`default\`, given, imply)
     VALUES (?, ?, ?, ?, ?, ?, CAST(? AS JSON), CAST(? AS JSON))`,
    vals,
  );
}

async function mapPool(items, concurrency, fn) {
  let i = 0;
  const results = new Array(items.length);
  async function worker() {
    while (i < items.length) {
      const idx = i++;
      results[idx] = await fn(items[idx], idx);
    }
  }
  await Promise.all(Array.from({ length: Math.min(concurrency, items.length) }, () => worker()));
  return results;
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.help) {
    console.log(`usage: node scripts/run_mathlib_latex.js [--limit N] [--batch N] [--concurrency N] [--dry-run]`);
    process.exit(0);
  }

  const conn = await connectMysql();
  try {
    const names = await listUnbuilt(conn, opts.limit);
    if (names.length === 0) {
      console.log('no unbuilt theorems found');
      return;
    }
    console.log(`unbuilt: ${names.length} batch=${opts.batch} concurrency=${opts.concurrency} dryRun=${opts.dryRun}`);

    // partition into batches
    const batches = [];
    for (let i = 0; i < names.length; i += opts.batch) {
      batches.push(names.slice(i, i + opts.batch));
    }

    if (opts.dryRun) {
      for (const b of batches.slice(0, 5)) {
        console.log(`DRY batch (${b.length}): ${b.slice(0, 3).join(', ')}${b.length > 3 ? ' ...' : ''}`);
      }
      if (batches.length > 5) console.log(`DRY ... +${batches.length - 5} more batches`);
      return;
    }

    const logPath = path.join('server', `_run_mathlib_latex_${new Date().toISOString().replace(/[:.]/g, '-')}.log`);
    const log = (line) => {
      const s = `[${new Date().toISOString()}] ${line}`;
      console.log(s);
      fs.appendFileSync(logPath, s + '\n');
    };
    log(`start batches=${batches.length} total=${names.length}`);

    let ok = 0;
    let fail = 0;
    let batchIdx = 0;

    await mapPool(batches, opts.concurrency, async (batch) => {
      const n = ++batchIdx;
      const t0 = Date.now();
      try {
        const results = runBatch(batch, opts.timeout * 1000);
        let batchOk = 0;
        let batchFail = 0;
        for (const json of results) {
          if (json.error) {
            batchFail++;
            // batch 1 → the failing theorem is identifiable; persist it
            if (batch.length === 1 && json.name) await markErrorRow(conn, json.name, 'Name.toJson failed');
            continue;
          }
          await updateMathlibRow(conn, json);
          batchOk++;
        }
        // theorems that didn't produce output (parse failure) count as failed
        const missing = batch.length - results.length;
        if (missing > 0) {
          batchFail += missing;
          // batch 1 crashed without an error object: persist the single theorem
          if (batch.length === 1) await markErrorRow(conn, batch[0], 'no output (panic/parse)');
        }
        ok += batchOk;
        fail += batchFail;
        const dt = ((Date.now() - t0) / 1000).toFixed(1);
        log(`(${n}/${batches.length}) ${dt}s ok=${batchOk} fail=${batchFail} (${batch[0]}…)`);
      } catch (e) {
        fail += batch.length;
        // batch 1: process-level crash or timeout — persist with reason
        let reason = 'process crash';
        if (batch.length === 1) {
          if (/ETIMEDOUT/.test(String(e?.message))) reason = `timeout ${opts.timeout}s`;
          try { await markErrorRow(conn, batch[0], reason); } catch { /* ignore */ }
        }
        const dt = ((Date.now() - t0) / 1000).toFixed(1);
        log(`(${n}/${batches.length}) ${dt}s ERROR: ${reason} (${batch[0]}…)`);
      }
    });

    log(`done ok=${ok} fail=${fail} total=${names.length} log=${logPath}`);
  } finally {
    await conn.end();
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url))) {
  main().catch((e) => {
    console.error(e);
    process.exit(1);
  });
}
