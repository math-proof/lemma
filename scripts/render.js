#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import mysql from 'mysql2/promise';
import { echo2vueFromSource, render2vueFromSource } from '../server/lean/index.js';
import { resolveLeanFile, promptLeanInput } from './lean/cliInput.js';
import { fileExists } from '../server/lean/modulePath.js';
import { replaceLemmaRow } from '../server/lean/replaceLemmaRow.js';

async function connectMysql() {
  const host = (process.env.MYSQL_HOST || '127.0.0.1').trim();
  const port = Number(process.env.MYSQL_PORT || 3306);
  const database = 'axiom';
  const candidates = [];
  if (process.env.MYSQL_HOST && process.env.MYSQL_PWD != null) {
    candidates.push({
      host,
      port,
      database,
      user: process.env.USER || process.env.USERNAME || 'prod',
      password: process.env.MYSQL_PWD,
    });
  }
  candidates.push({ host, port, database, user: 'prod', password: 'prod' });
  candidates.push({ host, port, database, user: 'user', password: 'user' });
  let last = null;
  for (const cfg of candidates) {
    try {
      const conn = await mysql.createConnection({ ...cfg, charset: 'utf8mb4' });
      return conn;
    } catch (e) {
      last = e;
    }
  }
  throw last ?? new Error('mysql connect failed');
}

export async function renderLeanSource(source, { echo = false, leanAbsPath, module } = {}) {
  const code = echo
    ? await echo2vueFromSource(source, { leanAbsPath, module })
    : render2vueFromSource(source, { proof: false });
  if (module != null) code.module = module;
  return code;
}

/** Lean `warning` / `info` do not fail `lake env lean`; echo must not treat them as errors. */
export function isNonFatalLeanDiagnostic(diag) {
  const kind = String(diag?.type ?? 'error').split('(')[0];
  return kind === 'warning' || kind === 'info';
}

/**
 * `echo2vue` currently parks every Lean diagnostic in `code.error`, including
 * linter warnings. Keep real errors there; move warnings/info to `code.warning`.
 */
export function demoteNonFatalLeanDiagnostics(code) {
  if (!code || typeof code !== 'object') return code;
  const diags = Array.isArray(code.error) ? code.error : [];
  if (!diags.length) return code;
  const fatal = [];
  const notes = [];
  for (const diag of diags) {
    if (isNonFatalLeanDiagnostic(diag)) notes.push(diag);
    else fatal.push(diag);
  }
  code.error = fatal;
  if (notes.length) {
    const prev = Array.isArray(code.warning) ? code.warning : [];
    code.warning = prev.concat(notes);
  }
  return code;
}

export async function renderLeanFile(leanInput, { echo = false } = {}) {
  const { abs, module, theorem } = resolveLeanFile(leanInput);
  if (!fileExists(abs)) throw new Error(`file not found: ${abs}`);
  if (theorem) throw new Error('render requires a Lemma/ file');
  // Logical start of this build; stored as meta.revision so a slower, older
  // build that acquires the row lock last can detect that it lost the race.
  const startedAt = Date.now();
  const source = fs.readFileSync(abs, 'utf8');
  const code = await renderLeanSource(source, { echo, leanAbsPath: abs, module });
  if (echo) demoteNonFatalLeanDiagnostics(code);
  const conn = await connectMysql();
  try {
    await replaceLemmaRow(conn, module, code, abs, startedAt);
  } finally {
    await conn.end();
  }
  return { module, abs, code };
}

export function renderFailureSummary(errors) {
  const parser = errors.filter(isParserError).length;
  const lean = errors.length - parser;
  return [
    parser && `${parser} internal parser error(s)`,
    lean && `${lean} Lean error(s)`,
  ].filter(Boolean).join(', ');
}

function isParserError(diag) {
  return String(diag?.info ?? '').startsWith('internal parser error:');
}

async function main() {
  const usage = 'usage: node scripts/render.js [--echo] <lean-file-or-module>';
  const args = process.argv.slice(2).filter((a) => a !== '--');
  if (args.includes('-h') || args.includes('--help')) {
    console.error(usage);
    process.exit(0);
  }
  const echo = args.includes('--echo');
  const unknown = args.filter((arg) => arg.startsWith('-') && arg !== '--echo');
  if (unknown.length) throw new Error(`Unknown render option: ${unknown[0]}`);

  const leanInput = args.find((a) => !a.startsWith('-')) || (await promptLeanInput());
  if (!leanInput) {
    console.error(usage);
    process.exit(2);
  }

  const { module, abs, code } = await renderLeanFile(leanInput, { echo });
  console.log(abs);
  // MySQL write is persistence, not success — Lean errors decide the exit status.
  const errors = Array.isArray(code?.error) ? code.error : [];
  const warnings = Array.isArray(code?.warning) ? code.warning : [];
  const isCrlf = (e) => /Carriage return/i.test(String(e?.info ?? ''));
  const crlf = errors.filter(isCrlf);
  const real = errors.filter((e) => !isCrlf(e));

  if (crlf.length) {
    console.error(
      `(note: ${crlf.length}× "Carriage return is not allowed in Lean" — convert the .lean file to LF)`,
    );
  }
  const parser = real.filter(isParserError);
  const leanErr = real.filter((e) => !isParserError(e));
  if (parser.length) {
    console.error(`\n${parser.length} internal parser error(s):`);
    for (const err of parser) console.error(err.info);
  }
  if (leanErr.length) {
    console.error(`\n${leanErr.length} Lean error(s):`);
    for (const err of leanErr) {
      const loc = err.line != null ? `:${err.line}` : '';
      const col = err.col != null ? `:${err.col}` : '';
      const typ = err.type || 'error';
      console.error(`--- ${typ}${loc}${col} ---`);
      if (err.code) console.error(err.code);
      if (err.info) console.error(err.info);
    }
  }
  if (warnings.length) {
    console.error(`\n${warnings.length} Lean warning(s):`);
    for (const warn of warnings) {
      const loc = warn.line != null ? `:${warn.line}` : '';
      const col = warn.col != null ? `:${warn.col}` : '';
      const typ = warn.type || 'warning';
      console.error(`--- ${typ}${loc}${col} ---`);
      if (warn.code) console.error(warn.code);
      if (warn.info) console.error(warn.info);
    }
  }

  if (errors.length) {
    console.error(
      `FAILED: wrote axiom.lemma module=${module} (${renderFailureSummary(errors)})`,
    );
    process.exitCode = 1;
  } else {
    console.log(`OK: replaced axiom.lemma module=${module}`);
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url))) {
  main().catch((e) => {
    console.error(e.message || e);
    process.exit(1);
  });
}

