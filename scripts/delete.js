#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import { existsSync, readFileSync, statSync, unlinkSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const repoRoot = fileURLToPath(new URL('../', import.meta.url));
const indexScript = 'server/leanInvertedIndex.js';

function normalize(input) {
  if (!input.endsWith('.lean')) return input.replace(/^Lemma\./, '');
  const marker = input.indexOf('Lemma/');
  const path = marker === -1 ? input : input.slice(marker + 'Lemma/'.length);
  const parts = path.slice(0, -'.lean'.length).split(/[/ \t\n]+/).filter(Boolean);
  if (parts[0] === 'Lemma') parts.shift();
  return parts.join('.');
}

function isFile(path) {
  return statSync(path, { throwIfNoEntry: false })?.isFile() ?? false;
}

function remove(path) {
  console.log('rm', path);
  try {
    unlinkSync(path);
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
}

function deleteIndexRows(module) {
  if (existsSync(new URL('../' + indexScript, import.meta.url))) {
    console.log(`MySQL axiom.lemma: delete module ${module} (via node)`);
    const result = spawnSync(process.execPath, [indexScript, '--delete-module', module], {
      cwd: repoRoot,
      stdio: 'inherit',
    });
    if (result.status === 0) return;
    console.error('warning: node delete of axiom.lemma / inverted failed; trying mysql client');
  }

  const { MYSQL_HOST, MYSQL_PORT, MYSQL_USER, MYSQL_PWD, USER } = process.env;
  const host = MYSQL_HOST || '127.0.0.1';
  const port = MYSQL_PORT || '3306';
  const candidates = [];
  if (MYSQL_HOST && MYSQL_PWD !== undefined) {
    candidates.push([MYSQL_USER || USER || 'prod', MYSQL_PWD]);
  }
  candidates.push(['prod', 'prod'], ['user', 'user'], ['', undefined]);

  let login;
  let mysql;
  for (const [user, password] of candidates) {
    const env = { ...process.env };
    delete env.LD_LIBRARY_PATH;
    if (password === undefined) delete env.MYSQL_PWD;
    else env.MYSQL_PWD = password;

    const args = [`-h${host}`, `-P${port}`];
    if (user) args.push(`-u${user}`);
    args.push('-Daxiom', '-N', '-e');
    mysql = sql => spawnSync('mysql', [...args, sql], { env, encoding: 'utf8' });
    const probe = mysql('SELECT 1');
    if (probe.error?.code === 'ENOENT') {
      console.error('warning: mysql client not found; skipped axiom.lemma / inverted delete');
      return;
    }
    if (probe.status === 0) {
      login = user || 'passwordless';
      break;
    }
  }

  if (!login) {
    console.error(`warning: could not connect to MySQL (${host}/axiom); skipped axiom.lemma / inverted delete`);
    return;
  }

  console.log(`MySQL axiom.lemma: delete module ${module} (login ${login}@${host})`);
  // A hex literal avoids SQL-mode-dependent backslash escaping.
  const quotedModule = /[\\\0]/.test(module)
    ? `X'${Buffer.from(module).toString('hex')}'`
    : `'${module.replaceAll("'", "''")}'`;
  const lookup = mysql(`\nSELECT id FROM lemma WHERE module = ${quotedModule};\n`);
  if (lookup.status !== 0) {
    console.error('warning: MySQL lemma lookup failed:');
    console.error(output(lookup));
    return;
  }

  const [id] = lookup.stdout.replaceAll('\r', '').split('\n');
  if (!id) {
    console.log(`MySQL: no axiom.lemma row for module=${module}`);
    return;
  }
  if (!/^\d+$/.test(id)) {
    console.error('warning: MySQL lemma lookup returned an invalid id; skipped axiom.lemma / inverted delete');
    return;
  }

  const deletion = mysql(`
DELETE FROM inverted WHERE id = ${id};
SELECT ROW_COUNT();
DELETE FROM lemma WHERE id = ${id};
SELECT ROW_COUNT();
`);
  if (deletion.status !== 0) {
    console.error('warning: MySQL lemma / inverted delete failed:');
    console.error(output(deletion));
    return;
  }

  const [invertedRows, lemmaRows = ''] = deletion.stdout.split(/\r?\n/);
  console.log(`MySQL rows affected: inverted=${invertedRows} lemma=${lemmaRows} (id=${id})`);
}

function output(result) {
  return ((result.stdout || '') + (result.stderr || '') || result.error?.message || '').replace(/\n+$/, '');
}

function main(input) {
  if (input === undefined) {
    console.error('usage: node scripts/delete.js <module-or-lean-path>');
    return 2;
  }

  const module = normalize(input.replaceAll('\\','/'));
  if (!module || module.split('.').some(part => !part || part.includes('/'))) {
    console.error('error: invalid lemma module');
    return 1;
  }
  const source = `Lemma/${module.replaceAll('.', '/')}.lean`;
  const echo = source.slice(0, -'.lean'.length) + '.echo.lean';
  console.log('src =', module);
  console.log('srcFile =', source);
  if (!isFile(source)) {
    console.log(`error: ${source} does not exist`);
    return 1;
  }

  const created = /^-- created on[^\S\r\n]*(\d{4}-\d\d-\d\d)\r?$/m
    .exec(readFileSync(source, 'utf8'))?.[1];
  if (created && created < '2024-07-01') {
    console.warn(`warning: ${source}: -- created on ${created} is earlier than 2024-07-01`);
    console.warn(`@py: ${source} is being deleted; follow py/AGENTS.md: find a semantically equivalent Lean lemma and rename the py module to it (do not modify given, imply, or proof body), then run ps1/run.ps1.`);
  }

  remove(source);
  if (isFile(echo)) remove(echo);
  deleteIndexRows(module);
  return 0;
}

process.exitCode = main(process.argv[2]);
