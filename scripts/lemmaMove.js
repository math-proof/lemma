#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { suggestExpressionPath } from './lemmaPath.js';

const root = path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const searchRoots = ['Lemma', 'Theorem', 'Def', 'Structure', 'Instance', 'Initialize', 'sympy'];
const isFile = (file) => fs.statSync(file, { throwIfNoEntry: false })?.isFile();
const escapeRegex = (value) => value.replace(/[.*+?^\x24{}()|[\]\\]/g, '\\$&');
const lines = (source) => source.split(/\r?\n/);
const privateLemma = (name) => new RegExp('^private lemma ' + name + '(?=\\s|:|$)');
const datePart = (value) => String(value).padStart(2, '0');
const leanIdentifier = /^[\p{L}_][\p{L}\p{N}_'!?]*$/u;

/** Unique `private lemma` name for a source merged into an already-existing file. */
function sublemmaName(destination, sourceLeaf) {
  const existing = new Set([...destination.matchAll(/^private lemma ([^\s:(]+)/gm)].map((match) => match[1]));
  let base = String(sourceLeaf || 'main').toLowerCase().replace(/[^\p{L}\p{N}_']+/gu, '_');
  if (!leanIdentifier.test(base) || base === 'main') base = 'main_sub';
  let name = base;
  for (let i = 2; existing.has(name); i++) name = base + '_' + i;
  return name;
}

function normalize(argument) {
  let value = argument.replaceAll('\\', '/');
  if (value.endsWith('.lean')) {
    value = value.slice(0, -5).replace(/^.*?(?:^|\/)(?:Lemma|Theorem)\//, '');
    value = value.replace(/^(?:Lemma|Theorem)\//, '');
  }
  value = value.replaceAll('/', '.').replace(/^(?:Lemma|Theorem)\./, '');
  if (value.split('.').some((part) => !/^[\p{L}\p{N}_'!?]+$/u.test(part))) {
    throw new Error('invalid module: ' + argument);
  }
  return value;
}

function* leanFiles(directory) {
  for (const entry of fs.readdirSync(directory, { withFileTypes: true })) {
    const file = path.join(directory, entry.name);
    if (entry.isDirectory()) yield* leanFiles(file);
    else if (entry.isFile() && entry.name.endsWith('.lean') && !entry.name.endsWith('.echo.lean')) {
      yield file;
    }
  }
}

function mergeSource(source, destination, name, today) {
  const main = privateLemma('main');
  const rename = (line) => line.replace(main, 'private lemma ' + name);
  if (destination === undefined) {
    let content = source.replace(/^private lemma main(?=\s|:|$)/gm, 'private lemma ' + name);
    if (/^-- updated on /m.test(content)) {
      return content.replace(/^-- updated on .*/gm, '-- updated on ' + today);
    }
    return content.replace(/([^\n])$/, '$1\n') + '-- updated on ' + today + '\n';
  }

  const sourceLines = lines(source);
  const body = sourceLines.filter((line) => !/^(?:import |open |-- created on |-- updated on )/.test(line))
    .map(rename);
  while (body.length && !body[0].trim()) body.shift();
  while (body.length && !body.at(-1).trim()) body.pop();

  const output = [];
  const imports = [];
  const seen = new Set(lines(destination).filter((line) => line.startsWith('import ')));
  let flushedImports = false;
  let flushedBody = false;
  let blank = 0;
  let created = '-- created on ' + today;
  function flushImports() {
    if (flushedImports) return;
    output.push(...imports);
    for (const line of sourceLines) {
      if (line.startsWith('import ') && !seen.has(line)) {
        output.push(line);
        seen.add(line);
      }
    }
    flushedImports = true;
  }
  function flushBody() {
    if (flushedBody) return;
    flushImports();
    blank = 0;
    if (body.length) output.push('', '', ...body, '');
    flushedBody = true;
  }
  for (const line of lines(destination)) {
    if (line.startsWith('import ')) imports.push(line);
    else if (/^-- (?:created|updated) on /.test(line)) {
      flushBody();
      if (line.startsWith('-- created on ')) created = line;
    } else if (!line.trim()) {
      flushImports();
      blank++;
    } else {
      flushImports();
      output.push(...Array(blank).fill(''), line);
      blank = 0;
    }
  }
  flushBody();
  return [...output, created, '-- updated on ' + today, ''].join('\n');
}

function updateMysql(src, dst, sublemma) {
  const host = process.env.MYSQL_HOST || '127.0.0.1';
  const port = process.env.MYSQL_PORT || '3306';
  function mysql(sql, [user, password]) {
    const env = { ...process.env };
    delete env.LD_LIBRARY_PATH;
    if (user) env.MYSQL_PWD = password;
    else delete env.MYSQL_PWD;
    const login = user ? ['-u' + user] : [];
    return spawnSync('mysql', ['-h' + host, '-P' + port, ...login, '-Daxiom', '-N', '-e', sql], {
      encoding: 'utf8', env,
    });
  }
  const candidates = [['prod', 'prod'], ['user', 'user'], []];
  if (process.env.MYSQL_HOST && process.env.MYSQL_PWD !== undefined) {
    candidates.unshift([process.env.MYSQL_USER || process.env.USER || 'prod', process.env.MYSQL_PWD]);
  }
  let login;
  for (const candidate of candidates) {
    const probe = mysql('SELECT 1', candidate);
    if (probe.error?.code === 'ENOENT') {
      console.warn('warning: mysql client not found; skipped axiom.lemma hierarchy update');
      return;
    }
    if (probe.status === 0) {
      login = candidate;
      break;
    }
  }
  if (!login) {
    console.warn('warning: could not connect to MySQL (' + host + '/axiom); skipped axiom.lemma hierarchy update');
    return;
  }

  const literal = (value) => "CONVERT(X'" + Buffer.from(value).toString('hex') + "' USING utf8mb4)";
  const oldModule = literal(src);
  const newModule = literal(dst);
  const oldImport = literal('Lemma.' + src);
  const newImport = literal('Lemma.' + dst);
  const updateImports = 'UPDATE lemma SET imports = JSON_REPLACE(imports, ' +
    "JSON_UNQUOTE(JSON_SEARCH(imports, 'one', " + oldImport + ')), ' + newImport +
    ') WHERE JSON_CONTAINS(imports, JSON_QUOTE(' + oldImport + ')); SELECT ROW_COUNT();';

  console.log('MySQL axiom.lemma: module ' + src + ' -> ' + dst + ' (login ' + (login[0] || 'passwordless') + '@' + host + ')');
  let srcId;
  let dstId;
  if (sublemma) {
    srcId = mysql('SELECT id FROM lemma WHERE module = ' + oldModule, login).stdout?.trim();
    dstId = mysql('SELECT id FROM lemma WHERE module = ' + newModule, login).stdout?.trim();
  }
  const merge = /^\d+$/.test(srcId) && /^\d+$/.test(dstId) && srcId !== dstId;
  const updateModule = merge
    ? 'DELETE FROM inverted WHERE id = ' + srcId + '; SELECT ROW_COUNT(); DELETE FROM lemma WHERE id = ' + srcId + ';'
    : 'UPDATE lemma SET module = ' + newModule + ' WHERE module = ' + oldModule + ';';
  const result = mysql('START TRANSACTION; ' + updateModule + ' SELECT ROW_COUNT(); ' + updateImports + ' COMMIT;', login);
  if (result.status !== 0) {
    console.warn('warning: MySQL hierarchy update failed:\n' + (result.stderr || result.error?.message || ''));
    return;
  }
  const [first, second, third] = result.stdout.trim().split(/\r?\n/);
  if (merge) {
    console.log('MySQL rows affected: inverted=' + first + ' deleted=' + second + ' imports=' + third + ' (merged into existing id=' + dstId + ')');
  } else {
    console.log('MySQL rows affected: module=' + first + ' imports=' + second);
    if (isFile(path.join(root, 'server', 'leanInvertedIndex.js'))) {
      const refresh = spawnSync(process.execPath, [path.join(root, 'server', 'leanInvertedIndex.js'), '--refresh-module', dst],
        { cwd: root, stdio: 'inherit' });
      if (refresh.status !== 0) console.warn('warning: inverted refresh failed for ' + dst);
    }
  }
}

function logRename(src, realDst, dst, sublemma, now, today) {
  const logFile = process.env.RENAME_LOG || path.join(root, 'scripts', 'lemmaMove.tsv');
  const offset = -now.getTimezoneOffset();
  const zone = (offset < 0 ? '-' : '+') + datePart(Math.floor(Math.abs(offset) / 60)) + datePart(Math.abs(offset) % 60);
  const time = [now.getHours(), now.getMinutes(), now.getSeconds()].map(datePart).join(':');
  const header = isFile(logFile) ? '' : '# timestamp\tsrc\treal_dst\tdst\tnote\n';
  fs.appendFileSync(logFile, header + [today + 'T' + time + zone, src, realDst, dst,
    sublemma ? 'sublemma=' + sublemma : ''].join('\t') + '\n');
  console.log('logged rename: ' + src + ' -> ' + realDst + ' (' + logFile + ')');
}

function renameModule(from, to) {
  const directories = searchRoots.filter((dir) => fs.statSync(dir, { throwIfNoEntry: false })?.isDirectory());
  if (!directories.length) throw new Error('no search directories (Lemma/ and sympy/ missing)');
  const src = normalize(from);
  const leanFile = (lib, mod) => path.join(lib, mod.replaceAll('.', '/') + '.lean');
  const lib = process.env.LEAN_LIB || ['Lemma', 'Theorem'].find((dir) => isFile(leanFile(dir, src)));
  if (!lib) throw new Error('no Lemma or Theorem file for ' + src);
  const srcFile = leanFile(lib, src);
  if (!isFile(srcFile)) throw new Error(srcFile + ' does not exist');
  // No destination: use the path lemmaPath would suggest for this file.
  let dst = normalize(to || suggestExpressionPath(srcFile).path);
  console.log('src =', src);
  let sublemma = /\.([a-z_]+)$/.exec(dst)?.[1];
  const realDst = sublemma ? dst.slice(0, -sublemma.length - 1) : dst;
  if (sublemma) {
    console.log('sublemma =', sublemma);
    console.log('real_dst =', realDst);
  }
  const dstFile = leanFile(lib, realDst);
  console.log('srcFile =', srcFile);
  console.log('dstFile =', dstFile);
  if (srcFile === dstFile) throw new Error(dstFile + ' is the source file');
  if (!sublemma && isFile(dstFile)) {
    const suffix = sublemmaName(fs.readFileSync(dstFile, 'utf8'), src.split('.').at(-1));
    console.warn(`warning: ${dstFile} exists; adding suffix "${suffix}" as a sublemma instead of \`main\``);
    sublemma = suffix;
    dst = `${realDst}.${suffix}`;
  }
  console.log('dst =', dst);

  const source = fs.readFileSync(srcFile, 'utf8');
  const created = /^-- created on[^\S\r\n]*(\d{4}-\d\d-\d\d)\r?$/m.exec(source)?.[1];
  const now = new Date();
  const today = [now.getFullYear(), now.getMonth() + 1, now.getDate()].map(datePart).join('-');
  const parent = path.dirname(dstFile);
  console.log('mkdir -p', parent);
  fs.mkdirSync(parent, { recursive: true });
  const destinationExists = isFile(dstFile);
  if (sublemma) {
    const named = privateLemma(sublemma);
    if (!lines(source).some((line) => privateLemma('main').test(line) || named.test(line))) {
      throw new Error(srcFile + ' has no private lemma main (or ' + sublemma + ') to merge as sublemma');
    }
    const destination = destinationExists ? fs.readFileSync(dstFile, 'utf8') : undefined;
    if (destinationExists && lines(destination).some((line) => named.test(line))) {
      throw new Error(dstFile + ' already contains private lemma ' + sublemma);
    }
    console.log((destinationExists ? 'merge ' + srcFile + ' -> ' + dstFile : 'create ' + dstFile + ' from ' + srcFile) +
      ' as private lemma ' + sublemma);
    fs.writeFileSync(dstFile, mergeSource(source, destination, sublemma, today), { flag: destinationExists ? 'w' : 'wx' });
    console.log('rm', srcFile);
    fs.unlinkSync(srcFile);
  } else {
    const echoPath = (file) => file.replace(/\.lean$/, '.echo.lean');
    const srcEcho = echoPath(srcFile);
    const dstEcho = echoPath(dstFile);
    const moveEcho = isFile(srcEcho);
    console.log('mv', srcFile, dstFile);
    if (destinationExists) throw new Error(dstFile + ' already exists');
    if (moveEcho && isFile(dstEcho)) throw new Error(dstEcho + ' already exists');
    fs.renameSync(srcFile, dstFile);
    if (moveEcho) {
      console.log('mv', srcEcho, dstEcho);
      fs.renameSync(srcEcho, dstEcho);
    }
  }

  const buildStem = path.join('.lake', 'build', 'lib', 'lean', lib, src.replaceAll('.', '/'));
  for (const ext of ['olean', 'ilean', 'trace', 'hash', 'c']) {
    for (const suffix of ['.' + ext, '.echo.' + ext]) {
      const file = buildStem + suffix;
      if (isFile(file)) {
        console.log('rm', file);
        fs.unlinkSync(file);
      }
    }
  }

  const srcPattern = escapeRegex(src);
  const [srcPackage] = src.split('.');
  const [dstPackage] = dst.split('.');
  const shortName = (module) => module.includes('.') ? module.slice(module.indexOf('.') + 1) : module;
  const srcShort = shortName(src);
  const dstShort = shortName(dst);
  const suffix = '((?:\\.[a-z_]+)*(?:\\b[^.\\r\\n]|$))';
  const qualified = new RegExp('\\b' + srcPattern + suffix, 'gm');
  const short = new RegExp('([^.]\\b|^)' + escapeRegex(srcShort) + suffix, 'gm');
  const hasShort = new RegExp('\\b' + escapeRegex(srcShort) + suffix, 'm');
  const hasDstOpen = new RegExp('open(?: [\\p{L}\\p{N}_.]+)* ' + escapeRegex(dstPackage) + '\\b', 'u');
  const importPattern = (mod) => new RegExp('^import Lemma\\.' + escapeRegex(mod) + '\\b', 'm');
  const oldImport = importPattern(src);
  const newImport = importPattern(realDst);
  if (sublemma) console.log('rewrite imports Lemma.' + srcPattern + ' -> Lemma.' + realDst + ' (dedupe)');
  console.log('srcReg = \\b' + srcPattern);
  console.log('package_src =', srcPackage);
  console.log('package_dst =', dstPackage);
  console.log('lemmaNameSrc =', escapeRegex(srcShort));
  console.log('lemmaNameDst =', dstShort);
  for (const directory of directories) {
    for (const file of leanFiles(directory)) {
      const original = fs.readFileSync(file, 'utf8');
      let content = original;
      if (sublemma && oldImport.test(content)) {
        content = newImport.test(content)
          ? content.replace(new RegExp(oldImport.source + '[^\\n]*(?:\\n|$)', 'gm'), '')
          : content.replace(new RegExp(oldImport.source, 'gm'), () => 'import Lemma.' + realDst);
      }
      content = content.replace(qualified, (_, tail) => dst + tail);
      if (srcPackage !== dstPackage && directory === 'Lemma' && hasShort.test(content)) {
        content = content.replace(/^[^\S\r\n]*open[^\S\r\n]+[^\r\n]*/gm, (line) => {
          const words = line.trim().split(/\s+/);
          return words.slice(1).includes(srcPackage) && !words.slice(1).includes(dstPackage)
            ? [...words, dstPackage].join(' ')
            : line;
        });
      }
      if ((srcPackage === dstPackage || srcShort !== dstShort) && hasDstOpen.test(content)) {
        content = content.replace(short, (_, prefix, tail) => prefix + dstShort + tail);
      }
      if (content !== original) fs.writeFileSync(file, content);
    }
  }

  updateMysql(src, realDst, sublemma);
  logRename(src, realDst, dst, sublemma, now, today);

  if (created && created < '2024-07-01') {
    console.warn('warning: ' + srcFile + ': -- created on ' + created + ' is earlier than 2024-07-01');
    console.warn('@py: ' + srcFile + ' was renamed to ' + dstFile + '; follow py/AGENTS.md (ps1/run.ps1 -> http://localhost:8080/py/ -> commit and push), don not modify proof code.');
  }
}

try {
  const [from, to] = process.argv.slice(2);
  if (!from) throw new Error('usage: node scripts/lemmaMove.js <source> [<destination>]');
  renameModule(from, to);
} catch (error) {
  console.error('error: ' + error.message);
  process.exitCode = 1;
}

