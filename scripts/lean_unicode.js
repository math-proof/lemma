#!/usr/bin/env node
/**
 * Seed `axiom.unicode` from Lean's vscode abbreviations plus `extra_unicode.json`.
 *
 * Port of the former `py/lean_unicode.py`. Node has no built-in Unicode
 * character-name lookup, so the `name` column is left untouched for rows that
 * already exist and is NULL for newly seen characters; `unicode`/`latex` are
 * refreshed on every run.
 *
 * Usage: node scripts/lean_unicode.js
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import mysql from 'mysql2/promise';
import { getMysqlConfig } from '../server/lean/fetchLemmaMysql.js';

const ROOT = path.dirname(path.dirname(fs.realpathSync(fileURLToPath(import.meta.url))));
const JSON_DIR = path.join(ROOT, 'server/json');
const ABBREVIATIONS = path.join(JSON_DIR, 'abbreviations.json');
const EXTRA = path.join(JSON_DIR, 'extra_unicode.json');
const BATCH = 5000;

const readJson = file => JSON.parse(fs.readFileSync(file, 'utf8'));

async function main() {
  if (!fs.existsSync(ABBREVIATIONS) || fs.statSync(ABBREVIATIONS).size === 0) {
    if (fs.existsSync(ABBREVIATIONS)) fs.rmSync(ABBREVIATIONS);
    process.stdout.write(execFileSync('bash', [path.join(ROOT, 'scripts/unicode.sh')], {
      cwd: ROOT,
      encoding: 'utf8',
    }));
    if (!fs.existsSync(ABBREVIATIONS) || fs.statSync(ABBREVIATIONS).size === 0) {
      throw new Error(`could not obtain ${path.relative(ROOT, ABBREVIATIONS)}; check that scripts/unicode.sh can reach GitHub`);
    }
  }

  const merged = { ...readJson(ABBREVIATIONS), ...readJson(EXTRA) };
  const char2tex = new Map();
  const word2tex = new Map();
  for (const [latex, char] of Object.entries(merged)) {
    // Count code points, not UTF-16 units: astral characters are still single chars.
    const mapping = [...char].length > 1 ? word2tex : char2tex;
    if (!mapping.has(char)) mapping.set(char, []);
    mapping.get(char).push(latex);
  }

  const rows = [];
  for (let codePoint = 0; codePoint <= 0x10ffff; codePoint += 1) {
    if (codePoint >= 0xd800 && codePoint <= 0xdfff) continue; // surrogates
    const char = String.fromCodePoint(codePoint);
    // Unassigned and private-use code points have no Unicode name.
    if (/[\p{Cn}\p{Co}]/u.test(char)) continue;
    const latex = char2tex.get(char);
    rows.push([char, null, latex ? JSON.stringify(latex) : null]);
  }
  for (const [word, latex] of word2tex) {
    rows.push([word, null, JSON.stringify(latex)]);
  }

  const config = getMysqlConfig();
  if (!config) throw new Error('MySQL is not configured (set MYSQL_HOST / MYSQL_PWD).');
  const connection = await mysql.createConnection({ ...config, charset: 'utf8mb4' });

  try {
    const [tables] = await connection.query("SHOW TABLES LIKE 'unicode'");
    if (tables.length === 0) {
      const createSql = fs.readFileSync(path.join(ROOT, 'scripts/sql/create/unicode.sql'), 'utf8');
      await connection.query(createSql);
    }

    let affected = 0;
    for (let i = 0; i < rows.length; i += BATCH) {
      const [result] = await connection.query(
        'INSERT INTO `unicode` (`unicode`, `name`, `latex`) VALUES ? '
        + 'ON DUPLICATE KEY UPDATE `latex` = VALUES(`latex`)',
        [rows.slice(i, i + BATCH)],
      );
      affected += result.affectedRows;
      process.stdout.write(`\r${Math.min(i + BATCH, rows.length)}/${rows.length}`);
    }
    process.stdout.write('\n');
    console.log(`${affected} rows loaded into table unicode`);

    const [latexNull] = await connection.query(
      "UPDATE `unicode` SET `latex` = NULL WHERE `latex` LIKE 'null'",
    );
    console.log(`${latexNull.affectedRows} rows were updated`);

    const [nameNull] = await connection.query(
      "UPDATE `unicode` SET `name` = NULL WHERE `name` LIKE 'null'",
    );
    console.log(`${nameNull.affectedRows} rows were updated`);

    const selectSql = fs.readFileSync(path.join(ROOT, 'scripts/sql/select/unicode.sql'), 'utf8');
    const [duplicates] = await connection.query(selectSql);
    for (const row of duplicates) console.log(row, 'is duplicate');
    if (duplicates.length === 0) console.log('no duplicate latex is found');
  } finally {
    await connection.end();
  }
}

await main();
