#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import { homedir } from 'node:os';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { syntheticModules, docstringGeneratedModules, declaresModuleName } from './bulkRunAttributes.js';

const root = fileURLToPath(new URL('../', import.meta.url));
const sqlString = value => "'" + value.replaceAll('\\', '\\\\').replaceAll("'", "''") + "'";
const list = values => [...values].map(sqlString).join(',');
const moduleName = file => file.slice(6, -5).replaceAll('/', '.');
const lemmaFile = module => 'Lemma/' + module.replaceAll('.', '/') + '.lean';
const sourceFile = file => file.endsWith('.lean') && !/\/test[^/]*\.lean$|\.echo\.lean$/.test(file);

function parseArgs(args) {
  let modules = [];
  let limit = 4096;
  let dryRun = false;
  for (let i = 0; i < args.length; i++) {
    const arg = args[i];
    if (arg === '-Modules' || arg === '-modules') {
      if (++i >= args.length) throw new Error(arg + ' requires a comma-separated module list');
      modules = args[i] ? args[i].split(',') : [];
      if (modules.at(-1) === '') modules.pop();
    } else if (arg === '-limit' || arg === '-Limit') {
      const value = args[++i];
      limit = Number(value);
      if (!/^\d+$/.test(value ?? '') || !Number.isSafeInteger(limit) || limit < 1) {
        throw new Error(arg + ' requires a positive integer');
      }
    } else if (arg === '--dry-run') {
      dryRun = true;
    } else if (arg.startsWith('-')) {
      throw new Error('unknown option: ' + arg);
    } else {
      modules.push(arg);
    }
  }
  return { modules, limit, dryRun };
}

function includesModule(patterns) {
  const matchers = patterns.map(pattern => {
    if (!/[.*]/.test(pattern)) return module => module === pattern || module.startsWith(pattern + '.');
    const glob = pattern.replace(/[\\^$.+(){}|]/g, '\\$&')
      .replaceAll('*', '.*').replaceAll('?', '.')
      .replace(/\[!/g, '[^');
    const regex = new RegExp('^' + glob + '$', 'u');
    return module => regex.test(module);
  });
  return module => !matchers.length || matchers.some(match => match(module));
}

function sectionKeys(modules) {
  const keys = modules.map(module => module.split('.')[0].replace(/[*?]/g, '')
    .replace(/[^A-Za-z0-9_-]/g, '_').replace(/^_|_$/g, ''));
  return [...new Set(keys.filter(Boolean))].sort();
}

function* walk(dir) {
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const file = dir + '/' + entry.name;
    if (entry.isDirectory()) yield* walk(file);
    if (entry.isFile()) yield file;
  }
}

function dateMetadata(source) {
  let created, updated;
  for (const line of source.replace(/\r?\n$/, '').split(/\r?\n/).slice(-3)) {
    const date = /^\s*--\s*(created|updated) on (\d{4}-\d\d-\d\d)\s*$/.exec(line);
    if (date?.[1] === 'created') created = date[2];
    if (date?.[1] === 'updated') updated = date[2];
  }
  if (!created) return [];
  return updated && updated !== created ? { created, updated } : { created };
}

function scan(modules, included) {
  const disk = new Map();
  const synthetic = new Set();
  const generated = new Map();
  const selectedRoots = new Set(modules.map(module => module.split(/[.*]/)[0]));
  let lineCount = 0;
  for (const file of walk('Lemma')) {
    if (!sourceFile(file)) continue;
    const module = moduleName(file);
    const selected = included(module);
    const countLines = !modules.length || selectedRoots.has(file.split('/')[1]);
    if (!selected && !countLines) continue;
    const source = fs.readFileSync(file, 'utf8').replaceAll('\r\n', '\n');
    if (countLines) lineCount += source.split('\n').length - Number(!source || source.endsWith('\n'));
    if (!selected) continue;
    const imports = [...source.matchAll(/^import[^\S\n]+([^\n]*)/gm)].map(match => match[1]);
    for (const name of imports) {
      if (!name || /["\\]/.test(name)) throw new Error('unexpected import name in ' + file + ': ' + name);
    }
    disk.set(module, { imports, date: dateMetadata(source) });
    // Preserve legacy generated rows that predate the docstring ownership flag.
    for (const target of syntheticModules(module, source, file)) {
      if (!fs.existsSync(lemmaFile(target))) {
        synthetic.add(target);
        generated.set(target, module);
      }
    }
    for (const target of docstringGeneratedModules(source)) {
      if (!fs.existsSync(lemmaFile(target))) {
        synthetic.add(target);
        generated.set(target, module);
      }
    }
  }
  return { disk, synthetic, generated, lineCount };
}

export function staleGeneratedRows(rows, { disk, generated, full, readSource }) {
  const synthetic = new Set();
  const retained = new Set();
  const stale = [];
  for (const row of rows) {
    if (row.attributeGenerated !== 'true' || disk.has(row.module)) continue;
    if (!full || generated.has(row.module)) {
      synthetic.add(row.module);
      continue;
    }
    const canonical = row.path;
    if (canonical && disk.has(canonical) &&
        !declaresModuleName(readSource ? readSource(canonical) : '', row.module)) {
      stale.push({ module: row.module, path: canonical });
    } else {
      retained.add(row.module);
    }
  }
  return { synthetic, retained, stale };
}

function diagnostics(log, included) {
  const plausible = new Set();
  const failed = [];
  const warnings = new Set();
  let failureList = false;
  for (const line of log.split(/\r?\n/)) {
    if (/Some required (targets|builds) logged failures:/.test(line)) {
      failureList = true;
      continue;
    }
    if (failureList && line.startsWith('- ')) {
      const module = line.slice(2);
      if (included(module.replace(/^Lemma\./, ''))) failed.push(module.replaceAll('.', '/') + '.lean');
      continue;
    }
    if (!line.startsWith('-')) failureList = false;
    const match = /^(warning|info): (?:\.\/)*([\p{L}\p{N}_'!₀-₉/]+\.lean):\d+:\d+:(.*)$/u.exec(line);
    if (!match) continue;
    const [, kind, file, message] = match;
    const module = file.replace(/\.lean$/, '').replaceAll('/', '.').replace(/^Lemma\./, '');
    if (!included(module)) continue;
    if (kind === 'warning' && message.startsWith(' declaration uses ' + String.fromCharCode(96) + 'sorry' + String.fromCharCode(96))) {
      plausible.add(file);
    } else {
      warnings.add(file);
    }
  }
  return { plausible: [...plausible].sort(), failed, warnings: [...warnings].sort() };
}

function syncSql(disk, issues) {
  const rows = [];
  const empty = "NULL, '[]', '[]', '{\"error\":[]}'";
  for (const [module, data] of disk) {
    rows.push('  (' + [sqlString(module), sqlString(JSON.stringify(data.imports)), empty,
      sqlString(JSON.stringify(data.date))].join(', ') + ')');
  }
  const statements = [];
  if (rows.length) {
    statements.push('INSERT INTO lemma (module, imports, header, declaration, lemma, meta, date) VALUES\n' +
      rows.join(',\n') + '\nON DUPLICATE KEY UPDATE imports = VALUES(imports), date = VALUES(date);');
  }
  if (disk.size) {
    statements.push("UPDATE lemma SET meta = JSON_SET(JSON_REMOVE(IFNULL(meta, '{}'), '$.attributeGenerated', '$.path'), '$.error', CAST('[]' AS JSON)) WHERE module IN (" +
      list(disk.keys()) + ');');
  }
  for (const [files, type, info] of [
    [issues.plausible, 'warning', "declaration uses 'sorry'"],
    [issues.failed, 'error', ''],
  ]) {
    for (const file of files) {
      const module = file.replace(/\.lean$/, '').replaceAll('/', '.').replace(/^Lemma\./, '');
      const error = sqlString(JSON.stringify([{ code: '', file: '', info, line: 0, type }]));
      statements.push("UPDATE lemma SET meta = JSON_SET(IFNULL(meta, '{}'), '$.error', CAST(" +
        error + ' AS JSON)) WHERE module = ' + sqlString(module) + ';');
    }
  }
  return statements.length ? statements.join('\n') + '\n' : '';
}

function affectedModules(disk, synthetic, oldImports, included) {
  const affected = new Set();
  const callers = new Map();
  const compact = value => value?.replace(/\s/g, '');
  for (const module of oldImports.keys()) {
    if (included(module) && !disk.has(module) && !synthetic.has(module)) affected.add(module);
  }
  for (const [module, { imports }] of disk) {
    if (compact(JSON.stringify(imports)) !== compact(oldImports.get(module))) affected.add(module);
    for (const name of imports) {
      const target = name.replace(/^Lemma\./, '');
      if (!callers.has(target)) callers.set(target, []);
      callers.get(target).push(module);
    }
  }
  // Set iteration visits modules added by earlier iterations.
  for (const module of affected) {
    for (const caller of callers.get(module) ?? []) affected.add(caller);
  }
  return affected;
}

function lock(file, shared, message) {
  const fd = fs.openSync(path.join('/tmp', file), 'a');
  const args = shared ? ['-s'] : [];
  const acquire = flags => spawnSync('flock', [...args, ...flags, '3'], {
    stdio: ['ignore', 'inherit', 'inherit', fd],
  });
  try {
    let result = acquire(['-n', '-E', '75']);
    if (result.status === 75) {
      console.log(message);
      result = acquire([]);
    }
    if (result.error || result.status !== 0) throw result.error ?? new Error('Cannot lock ' + file);
    return fd;
  } catch (error) {
    fs.closeSync(fd);
    throw error;
  }
}

function clean(full) {
  if (full) {
    for (const dir of ['.lake/build/ir', '.lake/build/lib']) {
      if (!fs.existsSync(dir)) continue;
      for (const file of walk(dir)) {
        if (!/\.(trace|olean|ilean|hash|c)$/.test(file)) continue;
        const base = file.split('/').slice(dir.endsWith('/lib') ? 4 : 3).join('/').split('.')[0];
        if (!fs.existsSync(base + '.lean')) fs.unlinkSync(file);
      }
    }
  }
  for (const file of walk('Lemma')) {
    if (file.endsWith('.echo.lean') && !fs.existsSync(file.split('.')[0] + '.lean')) fs.unlinkSync(file);
  }
  if (full) {
    function prune(dir) {
      for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
        if (entry.isDirectory() && entry.name !== '.git') prune(dir + '/' + entry.name);
      }
      if (dir !== '.') {
        try {
          fs.rmdirSync(dir);
        } catch (error) {
          if (!['ENOTEMPTY', 'EEXIST', 'ENOENT'].includes(error.code)) throw error;
        }
      }
    }
    prune('.');
  }
}

function printIssues({ plausible, failed, warnings }) {
  const groups = new Map();
  for (const file of [...plausible, ...failed, ...warnings]) {
    if (/^(?:\.lake|Mathlib|Lemma\/test)\//.test(file) || /\/test[^/]*\.lean$|\.echo\.lean$/.test(file)) continue;
    const parts = file.split('/');
    if (parts.length < 2) continue;
    const key = parts[0] === 'Lemma' && parts.length > 2 ? parts.slice(0, 2).join('/') : parts[0];
    if (!groups.has(key)) groups.set(key, new Set());
    groups.get(key).add(file);
  }
  for (const key of [...groups.keys()].sort()) {
    console.log('\nErrors, warnings, and sorries under ' + key + '/');
    for (const file of [...groups.get(key)].sort()) console.log(file);
  }
}

function run({ modules, limit, dryRun }) {
  const started = Date.now();
  const full = !modules.length;
  const included = includesModule(modules);
  const keys = sectionKeys(modules);
  if (!full && !keys.length) keys.push('mod');
  const tag = full ? '' : '.' + keys.join('+');
  const prefix = 'Lemma/test' + tag;
  const logFile = prefix + '.log';
  const sqlFile = 'scripts/sql/test' + tag + '.sql';
  if (dryRun) {
    const { disk, synthetic, generated, lineCount } = scan(modules, included);
    console.log('log = ' + logFile);
    console.log('SQL = ' + sqlFile);
    console.log('total theorems  = ' + disk.size);
    console.log('synthetic paths protected from cleanup = ' + synthetic.size);
    console.log('setup batches   = ' + Math.max(1, Math.ceil(disk.size / limit)));
    console.log('total lines     = ' + lineCount);
    return;
  }

  const env = { ...process.env, LEAN_NUM_THREADS: process.env.LEAN_NUM_THREADS || '4' };
  let lake = 'lake';
  const probe = spawnSync(lake, ['--version'], { env, stdio: 'ignore' });
  if (probe.error?.code === 'ENOENT') {
    lake = path.join(homedir(), '.elan', 'bin', process.platform === 'win32' ? 'lake.exe' : 'lake');
    if (!fs.existsSync(lake)) throw new Error('lake not found on PATH or in ~/.elan/bin');
    env.PATH = path.dirname(lake) + path.delimiter + env.PATH;
  } else if (probe.error) {
    throw probe.error;
  }
  const locks = [];
  let scratch;
  try {
    locks.push(lock('lean-run-all.lock', !full, full ?
      'waiting for another run to finish...' : 'waiting for a full run to finish...'));
    for (const key of keys) locks.push(lock('lean-run-section-' + key + '.lock', false,
      'waiting for another run ' + key + ' to finish...'));
    fs.mkdirSync('tmp', { recursive: true });
    scratch = fs.mkdtempSync('tmp/bulk-run-');
    const output = scratch + '/command.log';
    const capture = (command, args, input) => {
      const fd = fs.openSync(output, 'w');
      const result = (() => {
        try {
          return spawnSync(command, args, { env, input, stdio: [input === undefined ? 'ignore' : 'pipe', fd, fd] });
        } finally {
          fs.closeSync(fd);
        }
      })();
      if (result.error) throw result.error;
      if (result.signal) throw new Error(command + ' terminated by ' + result.signal);
      return { status: result.status, text: fs.readFileSync(output, 'utf8') };
    };

    console.log('log = ' + logFile);
    const { disk, synthetic, generated, lineCount } = scan(modules, included);
    const imports = [...disk.keys()].map(module => 'import Lemma.' + module + '\n');
    fs.writeFileSync(prefix + '.lean', imports.join(''));
    fs.writeFileSync(logFile, '');
    let leanLog = '';
    for (let i = 0; i < Math.max(1, Math.ceil(imports.length / limit)); i++) {
      const batch = prefix + '.' + i + '.lean';
      const source = imports.slice(i * limit, (i + 1) * limit).join('');
      fs.writeFileSync(batch, source);
      if (limit === 1) console.log('executing: ' + source.replaceAll('\n', ' '));
      const result = capture(lake, ['setup-file', batch]);
      const lines = result.text.replace(/\x1b\[[0-9;]*[A-Za-z]/g, '').replace(/\r?\n$/, '').split(/\r?\n/);
      lines.pop(); // Lake's final summary line
      const chunk = lines.length ? lines.join('\n') + '\n' : '';
      process.stdout.write(chunk);
      fs.appendFileSync(logFile, chunk);
      leanLog += chunk;
      if (result.status && !chunk) throw new Error('lake setup-file failed for ' + batch + '\n' + result.text);
    }
    fs.writeFileSync(prefix + '.lean', '');
    console.log('modules:');
    const issues = diagnostics(leanLog, included);
    const sql = syncSql(disk, issues);
    fs.writeFileSync(sqlFile, sql);
    for (const [label, files] of [['plausible', issues.plausible], ['failed', issues.failed], ['warning', issues.warnings]]) {
      console.log(label + ':');
      for (const file of files) console.log(file);
    }

    const mysql = (args, input) => {
      const result = capture('mysql', ['--port=' + (env.MYSQL_PORT || '3306'),
        '--default-character-set=utf8mb4', ...args], input);
      fs.writeFileSync(logFile, result.text);
      return result;
    };
    const check = result => {
      if (result.status !== 0) throw new Error(result.text.trim() || 'mysql exited with status ' + result.status);
      return result.text;
    };
    const select = () => mysql(['--batch', '--skip-column-names', '--raw', '-D', 'axiom', '-e',
      "SELECT module, imports, COALESCE(JSON_UNQUOTE(JSON_EXTRACT(meta, '$.attributeGenerated')), ''), COALESCE(JSON_UNQUOTE(JSON_EXTRACT(meta, '$.path')), '') FROM lemma"]);
    let snapshot = select();
    if (/Unknown database 'axiom'/.test(snapshot.text)) {
      console.log('CREATE DATABASE axiom;');
      check(mysql(['-e', 'CREATE DATABASE axiom;']));
      console.log("Database 'axiom' created successfully.");
      snapshot = select();
    }
    if (/Table 'axiom\.lemma' doesn't exist/.test(snapshot.text)) {
      check(mysql(['-D', 'axiom'], fs.readFileSync('scripts/sql/create/lemma.sql')));
      console.log("Table 'lemma' created successfully.");
      snapshot = select();
    }
    const oldImports = new Map();
    const snapshotRows = [];
    for (const line of check(snapshot).split(/\r?\n/)) {
      const [module, imports, attributeGenerated, path] = line.split('\t');
      if (module && imports) oldImports.set(module, imports);
      if (module) snapshotRows.push({ module, attributeGenerated, path: path || '' });
    }
    const classified = staleGeneratedRows(snapshotRows, {
      disk, generated, full,
      readSource: module => fs.readFileSync(lemmaFile(module), 'utf8'),
    });
    for (const module of classified.synthetic) synthetic.add(module);
    const generatedProtected = new Set([...synthetic, ...classified.retained]);
    if (sql) process.stdout.write(check(mysql(['-D', 'axiom'], sql)));
    if (full && classified.stale.length) {
      const clauses = classified.stale.map(({ module, path }) =>
        'module = ' + sqlString(module) +
        " AND JSON_UNQUOTE(JSON_EXTRACT(meta, '$.path')) = " + sqlString(path));
      process.stdout.write(check(mysql(['-D', 'axiom'],
        "DELETE FROM lemma WHERE COALESCE(JSON_UNQUOTE(JSON_EXTRACT(meta, '$.attributeGenerated')), '') = 'true' AND (" +
        clauses.join(' OR ') + ');\n')));
      console.log('retired ' + classified.stale.length + ' stale generated alias row(s)');
    }
    const keep = list([...disk.keys(), ...synthetic]);
    if (full && keep) {
      // Also protect rows inserted by docstring after the snapshot above.
      process.stdout.write(check(mysql(['-D', 'axiom'], 'DELETE FROM lemma WHERE module NOT IN (' + keep +
        ") AND COALESCE(JSON_UNQUOTE(JSON_EXTRACT(meta, '$.attributeGenerated')), '') <> 'true';\n")));
    } else if (!full) {
      console.log('-Modules set: skipping orphan delete');
    }

    const affected = affectedModules(disk, generatedProtected, oldImports, included);
    if (affected.size) {
      process.stdout.write(check(mysql(['-D', 'axiom'],
        "UPDATE lemma SET meta = JSON_SET(IFNULL(meta, '{}'), '$.callee', CAST('null' AS JSON)) WHERE module IN (" +
        list(affected) + ');\n')));
      console.log('invalidated meta.callee for ' + affected.size + ' module(s)');
    }
    const elapsed = Math.floor((Date.now() - started) / 1000);
    clean(full);
    console.log('seconds cost    = ' + elapsed);
    console.log('total theorems  = ' + disk.size);
    console.log('total plausible = ' + issues.plausible.length);
    console.log('total failed    = ' + issues.failed.length);
    console.log('total warning   = ' + issues.warnings.length);
    console.log('total lines     = ' + lineCount);
    printIssues(issues);
  } finally {
    if (scratch) {
      const log = scratch + '/command.log';
      if (fs.existsSync(log)) fs.unlinkSync(log);
      fs.rmdirSync(scratch);
    }
    for (const fd of locks.reverse()) fs.closeSync(fd);
  }
}

export function runBulk(args) {
  const options = parseArgs(args);
  const originalDirectory = process.cwd();
  process.chdir(root);
  try {
    run(options);
  } finally {
    process.chdir(originalDirectory);
  }
}
