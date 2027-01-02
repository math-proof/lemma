#!/usr/bin/env node
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { compileLemmaSource, suggestExpressionPath } from './lemmaPath.js';
import { compile } from '../server/parser/lean.js';
import { unwrappedCommand } from './defPath.js';
import { importEntries, importKey, minimizeImportsCompiled } from './prune_import.js';
import { collapseBlankRun, ensureImport, extractDefBlock, nextSiblingLine, precedingDocLine } from './defMove.js';

const root = path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const searchRoots = ['Lemma', 'Theorem', 'Def', 'Abbrev', 'Structure', 'Instance', 'Initialize'];
const isFile = (file) => fs.statSync(file, { throwIfNoEntry: false })?.isFile();
const escapeRegex = (value) => value.replace(/[.*+?^\x24{}()|[\]\\]/g, '\\$&');
const lines = (source) => source.split(/\r?\n/);
const privateLemma = (name) => new RegExp('^private lemma ' + name + '(?=\\s|:|$)');
const datePart = (value) => String(value).padStart(2, '0');
const explicitSuffix = /^[a-z_][a-z0-9_']*$/;

/** Parse `--suffix <semantic_name>` (also `--suffix=<name>`) anywhere among the positionals. */
export function parseArgs(argv) {
  const positional = [];
  let suffix;
  let lemma, dryRun = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--lemma' || arg.startsWith('--lemma=')) {
      if (lemma !== undefined) throw new Error('--lemma may only be given once');
      lemma = arg === '--lemma' ? argv[++i] : arg.slice('--lemma='.length);
      if (!lemma || lemma.startsWith('-')) throw new Error('missing value for --lemma');
    } else if (arg === '--dry-run') {
      dryRun = true;
    } else if (arg === '--suffix' || arg.startsWith('--suffix=')) {
      if (suffix !== undefined) throw new Error('--suffix may only be given once');
      const value = arg === '--suffix' ? argv[++i] : arg.slice('--suffix='.length);
      if (!value) throw new Error('missing value for --suffix');
      suffix = value;
    } else {
      positional.push(arg);
    }
  }
  if (lemma !== undefined) {
    if (positional.length !== 1)
      throw new Error('usage: node scripts/lemmaMove.js --lemma <name> [--suffix <name>] [--dry-run] <file.lean>');
    return { from: positional[0], lemma, dryRun, ...(suffix !== undefined && { suffix: validateSuffix(suffix) }) };
  }
  if (positional.length > 2) {
    throw new Error('usage: node scripts/lemmaMove.js <source> [<destination>] [--suffix <semantic_name>]');
  }
  return { from: positional[0], to: positional[1], suffix, ...(dryRun && { dryRun }) };
}

/** An explicit suffix becomes the published path component, so it must be a lowercase module part. */
export function validateSuffix(name) {
  if (!explicitSuffix.test(String(name ?? ''))) {
    throw new Error(`invalid --suffix "${name}": expected /^[a-z_][a-z0-9_']*$/; choose a semantic label describing the moved lemma's own statement`);
  }
  if (name === 'main') throw new Error('invalid --suffix "main": the merged sublemma needs a semantic name, not main');
  return name;
}

/** Destination exists and the caller did not supply a semantic sublemma label. */
function missingSuffixError({ src, realDst, dstFile }) {
  return new Error(
    `${dstFile} already exists, so moving ${src} would merge the lemmas into one file.\n` +
    '@coding-agent / programmer: a sublemma name is required — choose a semantic label that describes the moved lemma\'s own statement ' +
    '(not its source filename, and not a generated or numeric name), then re-run:\n' +
    `  node scripts/lemmaMove.js ${src} ${realDst} --suffix <semantic_name>`,
  );
}

function sublemmaCollisionError({ dstFile, sublemma, src, realDst }) {
  return new Error(
    `${dstFile} already contains private lemma ${sublemma}.\n` +
    '@coding-agent / programmer: sublemma names must be unique and semantic — choose a different label describing the moved lemma\'s distinct statement, ' +
    'then re-run (do not append _2/_3 or another generated counter):\n' +
    `  node scripts/lemmaMove.js ${src} ${realDst} --suffix <semantic_name>`,
  );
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

/** Rename `private lemma <from>` to `private lemma <to>` inside one file and stamp `-- updated on`. */
export function renamePrivateLemma(source, from, to, today) {
  const pattern = new RegExp('^private lemma ' + escapeRegex(from) + '(?=\\s|:|$)', 'gm');
  const content = source.replace(pattern, 'private lemma ' + to);
  if (/^-- updated on /m.test(content)) {
    return content.replace(/^-- updated on .*/gm, '-- updated on ' + today);
  }
  return content.replace(/([^\n])$/, '$1\n') + '-- updated on ' + today + '\n';
}

// Rename source bindings before shortening qualified destination references.
// A reference to the destination main must remain main after this pass.
function disambiguateSource(source, destination, name) {
  const declarations = text => {
    const result = new Map();
    mapLeanCode(text, code => {
      for (const match of code.matchAll(/^(?:@\[.*?\]\s*)?((?:private |public |noncomputable )*)(?:lemma|theorem|def|abbrev)\s+([\p{L}\p{N}_'!?]+)/gmu))
        result.set(match[2], match[1].includes('private'));
      return code;
    });
    return result;
  };
  const existing = declarations(destination);
  const incoming = declarations(source);
  const published = exportedPathDeclarations(compileLemmaSource(source));
  const replacements = new Map();
  if (incoming.get('main')) {
    if (existing.has(name) || incoming.has(name)) throw new Error('Duplicate merge name ' + name);
    replacements.set('main', name);
  }
  for (const [id, local] of incoming) {
    if (id === 'main' || !existing.has(id)) continue;
    if (!local || published.has(shortDeclarationSuffix(id)))
      throw new Error('Conflicting published declaration ' + id);
    const fresh = name + '_' + id;
    if (referencePattern(fresh).test(source + '\n' + destination))
      throw new Error('Conflicting helper name ' + fresh);
    replacements.set(id, fresh);
  }
  if (!replacements.size) return source;
  const pattern = referencePattern(...replacements.keys());
  const active = new Set();
  return mapLeanCode(source, code => code.replace(pattern, (id, at) => {
    const prefix = code.slice(0, at);
    if (/\bprivate\s+(?:noncomputable\s+)?(?:lemma|theorem|def|abbrev)\s+$/.test(prefix)) active.add(id);
    return active.has(id) ? replacements.get(id) : id;
  }));
}

export function mergeSource(source, destination, name, today, options = {}) {
  source = disambiguateSource(source, destination ?? '', name);
  if (destination === undefined) {
    const content = source;
    if (/^-- updated on /m.test(content)) {
      return content.replace(/^-- updated on .*/gm, '-- updated on ' + today);
    }
    return content.replace(/([^\n])$/, '$1\n') + '-- updated on ' + today + '\n';
  }

  const destinationLines = lines(destination);
  const sourceLines = lines(source);
  const sourceHeader = headerOpenLines(sourceLines);
  const destinationHeader = headerOpenLines(destinationLines);
  const mergedOpens = mergeHeaderOpenLines(destinationHeader.lines, sourceHeader.lines);
  const realDst = options.realDst;
  const skipDestinationImport = realDst
    ? new RegExp('^import Lemma\\.' + escapeRegex(realDst) + '(?:\\s|$)')
    : null;
  const seenAttributes = new Set(destinationLines.map(attributeLineKey).filter(Boolean));
  const seenOptions = new Set(destinationLines.map(optionLineKey).filter(Boolean));
  const body = [];
  for (let index = 0; index < sourceLines.length; index++) {
    const line = sourceLines[index];
    if (sourceHeader.indices.has(index)) continue;
    if (/^(?:import |-- created on |-- updated on )/.test(line)) continue;
    const attributeKey = attributeLineKey(line);
    if (attributeKey && seenAttributes.has(attributeKey)) continue;
    if (attributeKey) seenAttributes.add(attributeKey);
    const optionKey = optionLineKey(line);
    if (optionKey && seenOptions.has(optionKey)) continue;
    if (optionKey) seenOptions.add(optionKey);
    body.push(line);
  }
  if (realDst) {
    const rewritten = rewriteDestinationReferences(body.join('\n'), {
      realDst,
      destination: destination.replace(/\r\n?/g, '\n'),
      openedPackages: plainOpenedNames(sourceHeader.lines),
    });
    body.length = 0;
    body.push(...rewritten.split('\n'));
  }
  while (body.length && !body[0].trim()) body.shift();
  while (body.length && !body.at(-1).trim()) body.pop();

  const output = [];
  const imports = [];
  const seen = new Set(destinationLines.filter((line) => line.startsWith('import ')));
  let flushedImports = false;
  let flushedBody = false;
  let blank = 0;
  let created = '-- created on ' + today;
  function flushImports() {
    if (flushedImports) return;
    output.push(...imports);
    for (const line of sourceLines) {
      if (line.startsWith('import ') && !seen.has(line) && !skipDestinationImport?.test(line)) {
        output.push(line);
        seen.add(line);
      }
    }
    output.push(...mergedOpens);
    flushedImports = true;
  }
  function flushBody() {
    if (flushedBody) return;
    flushImports();
    blank = 0;
    // One blank line between the existing declaration and the appended
    // sublemma; a file with only imports still needs the header's two.
    if (body.length) output.push(...(hasPriorDeclaration ? [''] : ['', '']), ...body);
    flushedBody = true;
  }
  let hasPriorDeclaration = false;
  for (let index = 0; index < destinationLines.length; index++) {
    const line = destinationLines[index];
    if (destinationHeader.indices.has(index)) continue;
    if (line.startsWith('import ')) imports.push(line);
    else if (/^-- (?:created|updated) on /.test(line)) {
      flushBody();
      if (line.startsWith('-- created on ')) created = line;
    } else if (!line.trim()) {
      flushImports();
      blank++;
    } else {
      flushImports();
      hasPriorDeclaration = true;
      output.push(...Array(blank).fill(''), line);
      blank = 0;
    }
  }
  flushBody();
  const createdDate = /(\d{4}-\d\d-\d\d)/.exec(created)?.[1];
  const updated = createdDate === today ? [] : ['-- updated on ' + today];
  // `output` ends at the merged body's last line; the date footer is preceded
  // by exactly two blank lines.
  return [...output, '', '', created, ...updated, ''].join('\n');
}

/** Top-level header `open` lines that can be moved into the merged preamble. */
function headerOpenLines(fileLines) {
  const indices = new Set();
  const openLines = [];
  for (let index = 0; index < fileLines.length; index++) {
    const line = fileLines[index].trim();
    if (!line || /^--/.test(line)) continue;
    if (/^(?:(?:public|private)\s+)?import\b/.test(line)) continue;
    if (/^open(?:\s|$)/.test(line)) {
      if (!/(?:^|\s)in(?:\s|$)/.test(line.replace(/^open\b/, ''))) {
        indices.add(index);
        openLines.push(line);
      }
      continue;
    }
    if (/^(?:set_option|attribute|module|universe|variable)\b/.test(line)) continue;
    if (/^(?:@\[[^\n]*\]\s*)?public\s+(?:noncomputable\s+)?section\b/.test(line)) continue;
    break;
  }
  return { indices, lines: openLines };
}

function attributeLineKey(line) {
  const trimmed = String(line).trim().replace(/\s+--.*$/, '').trim();
  if (!/^attribute\b/.test(trimmed)) return null;
  return trimmed.replace(/\s+/g, ' ');
}

function optionLineKey(line) {
  const trimmed = String(line).trim().replace(/\s+--.*$/, '').trim();
  if (!/^set_option\b/.test(trimmed) || /\bin\s*$/.test(trimmed)) return null;
  return trimmed.replace(/\s+/g, ' ');
}

function plainOpenedNames(openLines) {
  const names = new Set();
  for (const line of openLines) {
    const trimmed = line.trim();
    if (!/^open(?:\s|$)/.test(trimmed) || /^open\s+scoped\b/.test(trimmed)) continue;
    const rest = trimmed.replace(/^open\s+/, '').trim();
    if (!rest || /[()]/.test(rest) || /\b(?:hiding|renaming)\b/.test(rest)) continue;
    if (/(?:^|\s)in(?:\s|$)/.test(rest)) continue;
    for (const name of rest.split(/\s+/)) if (name) names.add(name);
  }
  return names;
}

function mergeableOpenBody(body) {
  const trimmed = body.trim();
  return Boolean(trimmed) && !/[()]/.test(trimmed) &&
    !/\b(?:hiding|renaming)\b/.test(trimmed) && !/(?:^|\s)in(?:\s|$)/.test(trimmed);
}

function classifyOpenLine(line) {
  const trimmed = line.trim();
  const scoped = /^open\s+scoped\s+(.+)$/.exec(trimmed);
  if (scoped) {
    return mergeableOpenBody(scoped[1])
      ? { kind: 'scoped', names: scoped[1].trim().split(/\s+/) }
      : { kind: 'other', line: trimmed };
  }
  const plain = /^open\s+(.+)$/.exec(trimmed);
  if (plain && mergeableOpenBody(plain[1])) {
    return { kind: 'plain', names: plain[1].trim().split(/\s+/) };
  }
  return { kind: 'other', line: trimmed };
}

function mergeHeaderOpenLines(destinationOpenLines, sourceOpenLines) {
  const plain = [];
  const scoped = [];
  const other = [];
  const plainSeen = new Set();
  const scopedSeen = new Set();
  const otherSeen = new Set();
  const add = (line) => {
    const entry = classifyOpenLine(line);
    if (entry.kind === 'plain' || entry.kind === 'scoped') {
      const names = entry.kind === 'plain' ? plain : scoped;
      const seen = entry.kind === 'plain' ? plainSeen : scopedSeen;
      for (const name of entry.names) {
        if (seen.has(name)) continue;
        seen.add(name);
        names.push(name);
      }
      return;
    }
    if (entry.line && !otherSeen.has(entry.line)) {
      otherSeen.add(entry.line);
      other.push(entry.line);
    }
  };
  for (const line of destinationOpenLines) add(line);
  for (const line of sourceOpenLines) add(line);
  const out = [...other];
  if (plain.length) out.push('open ' + plain.join(' '));
  if (scoped.length) out.push('open scoped ' + scoped.join(' '));
  return out;
}

/** Apply `transform` only to Lean code, preserving line/block comments, docstrings, and strings. */
function mapLeanCode(text, transform) {
  let output = '';
  let codeStart = 0;
  let index = 0;
  const flushCode = (end) => {
    if (end > codeStart) output += transform(text.slice(codeStart, end));
  };
  while (index < text.length) {
    if (text.startsWith('--', index)) {
      flushCode(index);
      let end = text.indexOf('\n', index);
      if (end < 0) end = text.length;
      output += text.slice(index, end);
      index = end;
      codeStart = index;
      continue;
    }
    if (text.startsWith('/-', index)) {
      flushCode(index);
      let depth = 1;
      let end = index + 2;
      while (end < text.length && depth > 0) {
        if (text.startsWith('/-', end)) {
          depth++;
          end += 2;
        } else if (text.startsWith('-/', end)) {
          depth--;
          end += 2;
        } else {
          end++;
        }
      }
      output += text.slice(index, end);
      index = end;
      codeStart = index;
      continue;
    }
    if (text[index] === '"') {
      flushCode(index);
      let end = index + 1;
      while (end < text.length) {
        if (text[end] === '\\') end += 2;
        else if (text[end] === '"') {
          end++;
          break;
        } else end++;
      }
      output += text.slice(index, end);
      index = end;
      codeStart = index;
      continue;
    }
    index++;
  }
  flushCode(text.length);
  return output;
}

/** Local declaration names exported through `@[path]`, keyed by their unqualified path suffix. */
function exportedPathDeclarations(ast) {
  const declarations = new Map();
  let pendingPath = false;
  for (const node of ast?.args ?? []) {
    if (isTriviaNode(node)) continue;
    if (nodeType(node) === 'LeanDecorator') {
      if (hasAttribute(node)) pendingPath = true;
      continue;
    }
    const firstArg = Array.isArray(node?.args) ? node.args[0] : null;
    const attachedPath = nodeType(firstArg) === 'LeanDecorator' && hasAttribute(firstArg);
    if (isTrackedDeclaration(node)) {
      const declaration = declarationName(node);
      const suffix = shortDeclarationSuffix(declaration);
      if (suffix !== null && (pendingPath || attachedPath)) declarations.set(suffix, declaration);
    }
    pendingPath = false;
  }
  return declarations;
}

function rewriteDestinationReferences(text, { realDst, destination, openedPackages }) {
  if (!text || !realDst) return text;
  let exports = new Map();
  if (destination) {
    try {
      exports = exportedPathDeclarations(compileLemmaSource(destination));
    } catch {
      exports = new Map();
    }
  }
  if (!exports.has('')) exports.set('', 'main');
  const spellings = new Set([realDst]);
  for (const prefix of openedPackages ?? []) {
    const base = prefix.replace(/\.$/, '');
    if (base && realDst.startsWith(base + '.')) spellings.add(realDst.slice(base.length + 1));
  }
  const candidates = [...spellings].filter(Boolean).sort((a, b) => b.length - a.length);
  const rewriteCode = (chunk) => {
    let result = chunk;
    for (const candidate of candidates) {
      const pattern = new RegExp(
        '(?<![\\p{L}\\p{N}_\'!?.])' + escapeRegex(candidate) +
        '((?:\\.[\\p{L}_][\\p{L}\\p{N}_\'!?]*)*)(?![\\p{L}\\p{N}_\'!?])',
        'gu',
      );
      result = result.replace(pattern, (match, suffix) => {
        const target = exports.get(suffix);
        return target !== undefined ? target : match;
      });
    }
    return result;
  };
  return mapLeanCode(text, rewriteCode);
}

function mysqlCli(skipLabel) {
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
      console.warn('warning: mysql client not found; skipped ' + skipLabel);
      return null;
    }
    if (probe.status === 0) {
      login = candidate;
      break;
    }
  }
  if (!login) {
    console.warn('warning: could not connect to MySQL (' + host + '/axiom); skipped ' + skipLabel);
    return null;
  }
  return { host, login, mysql };
}

export function retiredGeneratedAliasSql(oldPublished) {
  const literal = (value) => "CONVERT(X'" + Buffer.from(value, 'utf8').toString('hex') + "' USING utf8mb4)";
  return 'DELETE FROM lemma WHERE module = ' + literal(oldPublished) +
    " AND COALESCE(JSON_UNQUOTE(JSON_EXTRACT(meta, '$.attributeGenerated')), '') = 'true'; SELECT ROW_COUNT();";
}

export function retireGeneratedAliasMysql(oldPublished, newPublished) {
  if (!oldPublished || oldPublished === newPublished) return { count: 0 };
  const client = mysqlCli('axiom.lemma generated-alias cleanup');
  if (!client) return { count: 0 };
  const result = client.mysql(retiredGeneratedAliasSql(oldPublished), client.login);
  if (result.status !== 0) {
    console.warn('warning: MySQL generated-alias cleanup failed:\n' + (result.stderr || result.error?.message || ''));
    return { count: 0 };
  }
  const count = Number(String(result.stdout || '').trim()) || 0;
  if (count > 0) {
    console.log('MySQL axiom.lemma: retired ' + count + ' stale generated alias row(s) for ' + oldPublished +
      (newPublished ? ' (published name now ' + newPublished + ')' : '') +
      ' (login ' + (client.login[0] || 'passwordless') + '@' + client.host + ')');
  }
  return { count };
}

function updateMysql(src, dst, sublemma, imports) {
  const client = mysqlCli('axiom.lemma hierarchy update');
  if (!client) return;
  const { host, login, mysql } = client;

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
  const syncDestination = imports === undefined ? '' :
    ' UPDATE lemma SET imports = ' + literal(JSON.stringify(imports)) + ' WHERE module = ' + newModule + ';';
  const result = mysql('START TRANSACTION; ' + updateModule + ' SELECT ROW_COUNT(); ' + updateImports + syncDestination + ' COMMIT;', login);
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

function logRename(src, realDst, dst, sublemma, now, today, marker = '') {
  const logFile = process.env.RENAME_LOG || path.join(root, 'scripts', 'lemmaMove.tsv');
  const offset = -now.getTimezoneOffset();
  const zone = (offset < 0 ? '-' : '+') + datePart(Math.floor(Math.abs(offset) / 60)) + datePart(Math.abs(offset) % 60);
  const time = [now.getHours(), now.getMinutes(), now.getSeconds()].map(datePart).join(':');
  const header = isFile(logFile) ? '' : '# timestamp\tsrc\treal_dst\tdst\tnote\n';
  const note = [sublemma ? 'sublemma=' + sublemma : '', marker].filter(Boolean).join(' ');
  fs.appendFileSync(logFile, header + [today + 'T' + time + zone, src, realDst, dst, note].join('\t') + '\n');
  console.log('logged rename: ' + src + ' -> ' + realDst + ' (' + logFile + ')');
}

/** Lean module target for a file inside one of the lake libraries. */
function lakeTarget(file) {
  const rel = path.relative(root, file).split(path.sep).join('/');
  const lib = searchRoots.find((dir) => rel.startsWith(dir + '/'));
  return lib ? lib + '.' + rel.slice(lib.length + 1, -'.lean'.length).replaceAll('/', '.') : null;
}

function artifactStem(lib, module) {
  return path.join(root, '.lake', 'build', 'lib', 'lean', lib, module.replaceAll('.', '/'));
}

/** Every artifact lake may have produced for a module, including `.echo.` variants. */
function artifactFiles(stems) {
  const files = new Set();
  for (const stem of stems) {
    const dir = path.dirname(stem);
    const leaf = path.basename(stem);
    if (!fs.statSync(dir, { throwIfNoEntry: false })?.isDirectory()) continue;
    for (const entry of fs.readdirSync(dir)) {
      if (entry.startsWith(leaf + '.') && isFile(path.join(dir, entry))) files.add(path.join(dir, entry));
    }
  }
  return [...files];
}

/** Save build artifacts before lake rebuilds them, so rollback restores the stale oleans too. */
function snapshotArtifacts(stems) {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'lemmaMove-'));
  const entries = artifactFiles(stems).map((file, index) => {
    const backup = path.join(directory, String(index));
    fs.copyFileSync(file, backup);
    return { file, backup };
  });
  return {
    restore() {
      for (const file of artifactFiles(stems)) fs.unlinkSync(file);
      for (const { file, backup } of entries) {
        fs.mkdirSync(path.dirname(file), { recursive: true });
        fs.copyFileSync(backup, file);
      }
      fs.rmSync(directory, { recursive: true, force: true });
    },
    discard() {
      fs.rmSync(directory, { recursive: true, force: true });
    },
  };
}

function removeArtifacts(stems) {
  for (const file of artifactFiles(stems)) {
    console.log('rm', path.relative(root, file));
    fs.unlinkSync(file);
  }
}

function lakeBuild(target) {
  console.log('lake build', target);
  const result = spawnSync('lake', ['build', target], {
    cwd: root,
    env: { ...process.env, LEAN_NUM_THREADS: '2' },
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
  });
  const output = [result.stdout, result.stderr, result.error?.message].filter(Boolean).join('\n');
  if (result.error) throw new Error(`could not run lake build ${target}: ${result.error.message}`);
  return { target, ok: result.status === 0, output };
}

function errorPathNormalizer(renamed) {
  const toSlash = (value) => String(value).replaceAll('\\', '/');
  const stripDot = (value) => toSlash(value).replace(/^(?:\.\/)+/, '');
  if (!renamed) return stripDot;
  const forms = (file) => new Set([
    stripDot(file),
    stripDot(path.resolve(root, file)),
  ]);
  const aliases = new Set([...forms(renamed.from), ...forms(renamed.to)]);
  const canonical = stripDot(path.relative(root, path.resolve(root, renamed.to))) || stripDot(renamed.to);
  return (file) => {
    const normalized = stripDot(file);
    return aliases.has(normalized) ? canonical : toSlash(file);
  };
}

/** Error identity counts; line/column shifts in a merged file are not new errors. */
export function errorFingerprints(output, renamed) {
  const normalizePath = errorPathNormalizer(renamed);
  const normalizeMessage = (message) => {
    if (!renamed?.fromModule || !renamed?.toModule || renamed.fromModule === renamed.toModule) return message;
    return String(message).replaceAll(renamed.toModule, renamed.fromModule);
  };
  const errors = new Map();
  const add = (key) => errors.set(key, (errors.get(key) ?? 0) + 1);
  for (const line of String(output).split(/\r?\n/)) {
    const located = /^(.*\.lean):\d+:\d+: error: (.*)$/.exec(line) ??
      /^error: (.*\.lean):\d+:\d+: (.*)$/.exec(line);
    if (located) {
      add(`${normalizePath(located[1])}: ${normalizeMessage(located[2])}`);
      continue;
    }
    // Lake reports a failed dependency without a line or column. Compare
    // the moved file's path as above, retaining the failing import itself.
    const dependency = /^error: (.+\.lean): (bad import .+)$/.exec(line);
    if (dependency) {
      add(`error: ${normalizePath(dependency[1])}: ${normalizeMessage(dependency[2])}`);
    } else if (/^error:/.test(line) && !/build failed/i.test(line)) add(normalizeMessage(line.trim()));
  }
  return errors;
}

/** Every post error must have at least as many matching pre-existing occurrences. */
export function novelErrors(after, before) {
  const remaining = new Map(before);
  const novel = [];
  for (const [error, count] of after) {
    const old = remaining.get(error) ?? 0;
    if (count > old) novel.push(error);
    if (old >= count) remaining.set(error, old - count);
    else remaining.delete(error);
  }
  return novel;
}

const nodeType = (node) => node?.constructor?.name ?? '';
const TRIVIA_TYPES = new Set(['LeanCaret', 'LeanLineComment', 'LeanBlockComment', 'LeanDocString']);
const HEADER_WRAPPERS = new Set([
  'LeanArgsIndented', 'LeanArgsSpaceSeparated', 'LeanArgsNewLineSeparated',
  'LeanArgsCommaSeparated', 'LeanSemicolon',
  'LeanStatements', 'LeanParenthesis', 'LeanBracket', 'LeanBrace',
]);
const ATTRIBUTE_LIST_TYPES = new Set([
  'LeanArgsIndented', 'LeanArgsNewLineSeparated', 'LeanArgsCommaSeparated',
  'LeanSemicolon',
]);
const ATTRIBUTE_BLOCK_TYPES = new Set([
  'LeanArgsIndented', 'LeanArgsSpaceSeparated', 'LeanArgsNewLineSeparated',
]);
const DECLARATION_TYPES = new Set(['LeanLemma', 'LeanTheorem', 'LeanDef', 'LeanAbbrev']);
const DECLARATION_KEYWORDS = new Set(['lemma', 'theorem', 'def', 'abbrev']);

function isTriviaNode(node) {
  if (!node || typeof node !== 'object') return true;
  return TRIVIA_TYPES.has(nodeType(node)) ||
    (typeof node.is_comment === 'function' && node.is_comment());
}

function quotedText(node) {
  const inner = propertyText(node?.arg ?? node?.args?.[0]);
  return inner == null ? null : `«${inner}»`;
}

function propertyText(node) {
  const type = nodeType(node);
  if (type === 'LeanToken') return node.text ?? null;
  if (type === 'LeanProperty') {
    const lhs = propertyText(node.lhs ?? node.args?.[0]);
    const rhs = propertyText(node.rhs ?? node.args?.[1]);
    if (lhs == null) return rhs;
    if (rhs == null) return lhs;
    return `${lhs}.${rhs}`;
  }
  if (type === 'LeanDoubleAngleQuotation') return quotedText(node);
  return null;
}

function declarationHeaderName(node) {
  if (!node || typeof node !== 'object' || isTriviaNode(node)) return null;
  const type = nodeType(node);
  if (type === 'LeanToken') return node.text ?? null;
  if (type === 'LeanProperty') return propertyText(node);
  if (type === 'LeanDoubleAngleQuotation') return quotedText(node);
  if (type === 'LeanAssign' || type === 'LeanColon') {
    return declarationHeaderName(node.lhs ?? node.args?.[0]);
  }
  if (HEADER_WRAPPERS.has(type)) {
    for (const child of node.args ?? []) {
      const name = declarationHeaderName(child);
      if (name != null) return name;
    }
  }
  return null;
}

function declarationName(decl) {
  let assignment = decl?.assignment;
  if (nodeType(assignment) !== 'LeanAssign') {
    assignment = (decl?.args ?? []).find((arg) => nodeType(arg) === 'LeanAssign') ?? null;
  }
  if (!assignment) return null;
  let sig = assignment.lhs ?? assignment.args?.[0] ?? null;
  while (nodeType(sig) === 'LeanAssign' || nodeType(sig) === 'LeanColon') {
    sig = sig.lhs ?? sig.args?.[0] ?? null;
  }
  return declarationHeaderName(sig);
}

function isTrackedDeclaration(node) {
  return node && typeof node === 'object' &&
    DECLARATION_TYPES.has(nodeType(node)) &&
    DECLARATION_KEYWORDS.has(node.func);
}

function attributeItemName(node) {
  if (isTriviaNode(node)) return null;
  const type = nodeType(node);
  if (type === 'LeanToken') return node.text ?? null;
  if (type === 'LeanProperty') return propertyText(node);
  if (type === 'LeanDoubleAngleQuotation') return quotedText(node);
  if (type === 'LeanParenthesis') return attributeItemName(node.arg ?? node.args?.[0]);
  if (type === 'LeanArgsSpaceSeparated') {
    for (const child of node.args ?? []) {
      if (isTriviaNode(child)) continue;
      if (nodeType(child) === 'LeanToken' && (child.text === 'local' || child.text === 'scoped')) continue;
      return attributeItemName(child);
    }
    return null;
  }
  if (ATTRIBUTE_LIST_TYPES.has(type)) {
    for (const child of node.args ?? []) {
      const name = attributeItemName(child);
      if (name != null) return name;
    }
  }
  return null;
}

function collectAttributeNames(node, names) {
  if (isTriviaNode(node)) return;
  const type = nodeType(node);
  if (ATTRIBUTE_LIST_TYPES.has(type)) {
    for (const child of node.args ?? []) collectAttributeNames(child, names);
    return;
  }
  if (type === 'LeanBracket' || type === 'LeanParenthesis' || type === 'LeanBrace' ||
      type === 'LeanGet' || type === 'LeanAssign' || type === 'LeanColon') return;
  const name = attributeItemName(node);
  if (name != null) names.push(name);
}

function collectAttributeContents(node, contents) {
  if (isTriviaNode(node)) return;
  const type = nodeType(node);
  if (type === 'LeanDecorator') {
    collectAttributeContents(node.arg ?? node.args?.[0], contents);
    return;
  }
  if (type === 'LeanBracket') {
    contents.push(node.arg ?? node.args?.[0]);
    return;
  }
  if (type === 'LeanGet') {
    const lhs = node.lhs ?? node.args?.[0];
    if (nodeType(lhs) === 'LeanToken' && lhs.text === '@') {
      const rhs = node.rhs ?? node.args?.[1];
      if (nodeType(rhs) === 'LeanBracket') collectAttributeContents(rhs, contents);
      else contents.push(rhs);
    }
    return;
  }
  if (ATTRIBUTE_BLOCK_TYPES.has(type)) {
    for (const child of node.args ?? []) collectAttributeContents(child, contents);
    return;
  }
  contents.push(node);
}

function hasAttribute(attr, name = 'path') {
  const contents = [];
  collectAttributeContents(attr, contents);
  return contents.some((content) => {
    const names = [];
    collectAttributeNames(content, names);
    return names.includes(name);
  });
}

function shortDeclarationSuffix(name) {
  if (name == null || name === '') return null;
  return name === 'main' ? '' : '.' + name.charAt(0).toLowerCase() + name.slice(1);
}

/** Unqualified suffixes (`''`, `.foo`, ...) exported by declarations in a parsed module. */
function exportedShortSuffixes(ast) {
  const pathSuffixes = new Set();
  const anyPrivateSuffixes = new Set();
  let pendingPath = false;
  let sawPath = false;
  for (const node of ast?.args ?? []) {
    if (isTriviaNode(node)) continue;
    if (nodeType(node) === 'LeanDecorator') {
      if (hasAttribute(node)) {
        sawPath = true;
        pendingPath = true;
      }
      continue;
    }
    const firstArg = Array.isArray(node?.args) ? node.args[0] : null;
    const attachedPath = nodeType(firstArg) === 'LeanDecorator' && hasAttribute(firstArg);
    if (attachedPath) sawPath = true;
    if (isTrackedDeclaration(node)) {
      const suffix = shortDeclarationSuffix(declarationName(node));
      if (suffix !== null) {
        if (pendingPath || attachedPath) pathSuffixes.add(suffix);
        if (/\bprivate\b/.test(String(node.kwargs?.accessibility ?? ''))) anyPrivateSuffixes.add(suffix);
      }
      pendingPath = false;
    } else {
      pendingPath = false;
    }
  }
  return sawPath ? pathSuffixes : anyPrivateSuffixes;
}

/** Published spelling: `main` is the bare module, any other lemma is `Module.<lemma>`. */
function publishedName(module, lemma) {
  return lemma === 'main' ? module : module + '.' + lemma;
}

/**
 * Same-file published rename inside `Module.lean`:
 * `Module` → `Module.tf` (`main` → `tf`), `Module.tf` → `Module` (`tf` → `main`),
 * and `Module.tf` → `Module.torch` (`tf` → `torch`).
 * `import Lemma.<Module>` stays, and other suffixes (`Module.helper`) stay.
 */
export function makeInPlaceRewriter(options) {
  const module = options.module ?? options.src;
  const fromLemma = options.fromLemma ?? 'main';
  const toLemma = options.toLemma ?? options.sublemma;
  const moduleShort = options.moduleShort ?? options.srcShort;
  const srcPackage = options.srcPackage;
  const fromPublished = publishedName(module, fromLemma);
  const toPublished = publishedName(module, toLemma);
  const fromShort = publishedName(moduleShort, fromLemma);
  const toShort = publishedName(moduleShort, toLemma);
  const published = (from, to, bare) => {
    const end = bare
      ? '(?:\\.main\\b|(?![.\\p{L}\\p{N}_\'!?]))'
      : '(?![\\p{L}\\p{N}_\'!?])';
    const pattern = new RegExp(
      '(?<![\\p{L}\\p{N}_\'!?.])' + escapeRegex(from) + end,
      'gu',
    );
    return (text) => text.replace(pattern, to);
  };
  const rewriteQualified = published(fromPublished, toPublished, fromLemma === 'main');
  const rewriteShort = published(fromShort, toShort, fromLemma === 'main');
  const hasPackageOpen = new RegExp('open(?: [\\p{L}\\p{N}_.]+)* ' + escapeRegex(srcPackage) + '\\b', 'u');
  const importLine = /^[^\S\r\n]*import\b[^\n]*/gm;
  return (original, file) => {
    const imports = [];
    const shielded = original.replace(importLine, (line) => {
      imports.push(line);
      return `\0IMPORT${imports.length - 1}\0`;
    });
    let content = mapLeanCode(shielded, rewriteQualified);
    const relative = file ? path.relative(root, file) : '';
    const isLemmaFile = !file
      || relative.split(path.sep)[0] === 'Lemma'
      || String(file).split(path.sep).includes('Lemma');
    if (isLemmaFile && hasPackageOpen.test(original)) content = mapLeanCode(content, rewriteShort);
    return content.replace(/\0IMPORT(\d+)\0/g, (_, index) => imports[Number(index)]);
  };
}

// A standalone A.of.B can share its name with the mpr of A.is.B or mp of B.is.A.
function implicationProviders(pkg, short) {
  const parts = short.split('.of.');
  if (parts.length !== 2) return [];
  const [a, b] = parts;
  const providers = [];
  for (const [lhs, rhs, attr] of [[a, b, 'mpr'], [b, a, 'mp']]) {
    const module = `Lemma.${pkg}.${lhs}.is.${rhs}`;
    const file = path.resolve(root, module.replaceAll('.', '/') + '.lean');
    if (!isFile(file)) continue;
    const ast = compileLemmaSource(fs.readFileSync(file, 'utf8'));
    if (ast.args.some(node => isTrackedDeclaration(node) && declarationName(node) === 'main' &&
        node.attribute && hasAttribute(node.attribute) && hasAttribute(node.attribute, attr))) {
      providers.push({ module, file });
    }
  }
  return providers;
}

export function makeRewriter({ src, realDst, dst, sublemma, srcShort, dstShort, srcPackage, dstPackage, source, ast }) {
  const srcPattern = escapeRegex(src);
  // Ordinary declarations keep their namespace when only the file moves.
  // No declaration parser is needed for a module without path exports.
  if (ast == null && source !== undefined && !sublemma && !/@\[[^\]]*\bpath\b/.test(source) &&
      !/\bprivate\s+lemma\s+main\b/.test(source)) {
    const moduleImport = new RegExp('^([\\t ]*(?:public\\s+)?(?:meta\\s+)?import\\s+Lemma\\.)' +
      srcPattern + '(?=\\s|$)', 'gm');
    return text => text.includes(src) ? text.replace(moduleImport, (_, prefix) => prefix + realDst) : text;
  }
  const tail = "((?:\\.[a-z0-9_']+)*(?:\\b[^.\\r\\n]|$))";
  // `\b` also matches after `.`, so `Theorem.ZMod.Foo` would be rewritten when
  // moving the Lemma module `ZMod.Foo`. Keep a non-Lemma library prefix intact.
  const qualified = new RegExp('((?:[\\p{L}_][\\p{L}\\p{N}_\'!?]*\\.)*)' + srcPattern + tail, 'gmu');
  const short = new RegExp('([^.]\\b|^)' + escapeRegex(srcShort) + "((?:\\.[a-z0-9_']+)*)(?=\\b[^.\\r\\n]|$)", 'gm');
  const hasShort = new RegExp('\\b' + escapeRegex(srcShort) + "((?:\\.[a-z0-9_']+)*)(?=\\b[^.\\r\\n]|$)", 'gm');
  let allowedShort = null;
  if (ast != null) allowedShort = exportedShortSuffixes(ast);
  else if (source !== undefined) {
    allowedShort = exportedShortSuffixes(compileLemmaSource(String(source).replace(/\r/g, '')));
  }
  const providers = sublemma ? [] : implicationProviders(srcPackage, srcShort);
  const hasShortReference = (content) => {
    hasShort.lastIndex = 0;
    for (let match; (match = hasShort.exec(content));) {
      if (!allowedShort || allowedShort.has(match[1])) return true;
    }
    return false;
  };
  const hasDstOpen = new RegExp('open(?: [\\p{L}\\p{N}_.]+)* ' + escapeRegex(dstPackage) + '\\b', 'u');
  const sibling = suffix => sublemma && [...(allowedShort ?? [])].some(part =>
    part && suffix.startsWith(part) && !/[\p{L}\p{N}_'!?]/u.test(suffix[part.length] ?? ''));
  const oldImport = new RegExp('^import Lemma\\.' + srcPattern + '\\b', 'm');
  const oldImportLine = new RegExp('^import Lemma\\.' + srcPattern + '\\b[^\\n]*(?:\\n|$)', 'gm');
  const newImport = new RegExp('^import Lemma\\.' + escapeRegex(realDst) + '\\b', 'm');
  /**
   * A short name such as `Eq.of.All_In.All_In` under `open Set Finset` can
   * resolve to a different package's identically named lemma. When another
   * opened package explicitly imports `<package>.<srcShort>`, rewriting the
   * short spelling would break that resolution (and Lean would still not see
   * the moved module), so leave short references alone. Qualified references
   * and import lines keep their own, unambiguous rewrite.
   */
  const hasConflictingShortImport = (text) => {
    const packages = new Set();
    for (const line of text.match(/^[^\S\r\n]*open\b[^\r\n]*/gm) ?? []) {
      for (const word of line.trim().split(/\s+/).slice(1)) {
        if (/^[\p{L}_][\p{L}\p{N}_']*$/u.test(word)) packages.add(word);
      }
    }
    packages.delete('scoped');
    packages.delete(srcPackage);
    packages.delete(dstPackage);
    if (!packages.size) return false;
    const conflicting = new RegExp(
      '^[\\t ]*(?:public\\s+)?import Lemma\\.(?:' +
      [...packages].map(escapeRegex).join('|') + ')\\.' + escapeRegex(srcShort) + '\\b', 'm');
    return conflicting.test(text);
  };
  return (original, file) => {
    if (!original.includes(srcShort)) return original;
    if (providers.length) {
      const imports = new Set(importEntries(original).map(entry => entry.module));
      if (!imports.has('Lemma.' + src) && providers.some(provider =>
        imports.has(provider.module) || (file && path.resolve(root, file) === provider.file))) return original;
    }
    let content = original;
    // A bare type like Nonempty may occur in hundreds of files that never
    // imported the lemma. Opening the destination is no evidence of use.
    const shortResolvedElsewhere = hasConflictingShortImport(original) ||
      (srcPackage !== dstPackage && !new RegExp(
        '^[ \\t]*(?:public\\s+)?(?:meta\\s+)?import\\s+Lemma\\.' + srcPattern + '(?=\\s|$)', 'm'
      ).test(original));
    if (sublemma && oldImport.test(content)) {
      content = newImport.test(content)
        ? content.replace(oldImportLine, '')
        : content.replace(new RegExp(oldImport.source, 'gm'), () => 'import Lemma.' + realDst);
    }
    content = content.replace(qualified, (match, prefix, suffix, offset) => {
      const head = prefix.replace(/\.$/, '').split('.')[0];
      if (head && head !== 'Lemma') return match;
      // Moving a module does not rename a coincidentally matching namespace.
      if (!head && /^\s*(?:namespace|end)\s+$/u.test(
        content.slice(content.lastIndexOf('\n', offset) + 1, offset))) return match;
      return prefix + (sibling(suffix) ? realDst : dst) + suffix;
    });
    const isLemmaFile = !file || path.relative(root, file).split(path.sep)[0] === 'Lemma';
    if (!shortResolvedElsewhere && srcPackage !== dstPackage && isLemmaFile && hasShortReference(content)) {
      content = content.replace(/^[^\S\r\n]*open[^\S\r\n]+[^\r\n]*/gm, (line) => {
        const words = line.trim().split(/\s+/);
        return words.slice(1).includes(srcPackage) && !words.slice(1).includes(dstPackage)
          ? [...words, dstPackage].join(' ')
          : line;
      });
    }
    if (!shortResolvedElsewhere && (srcPackage === dstPackage || srcShort !== dstShort) && hasDstOpen.test(content)) {
      content = content.replace(short, (match, prefix, suffix) => {
        if (allowedShort && !allowedShort.has(suffix)) return match;
        return prefix + (sibling(suffix) ? realDst.slice(dstPackage.length + 1) : dstShort) + suffix;
      });
    }
    return content;
  };
}

let activeTransaction = null;

function rollbackActiveTransaction() {
  const transaction = activeTransaction;
  if (!transaction) return;
  activeTransaction = null;
  console.error('rolling back files and build artifacts');
  for (const [file, content] of transaction.files) {
    if (content === null) {
      if (isFile(file)) fs.unlinkSync(file);
    } else {
      fs.mkdirSync(path.dirname(file), { recursive: true });
      fs.writeFileSync(file, content);
    }
  }
  transaction.artifacts.restore();
}

/**
 * Resolve `{realDst, dst, sublemma}`. Historically a final lowercase component
 * in `<destination>` denotes the sublemma (`...Injective.injective`). With an
 * explicit `--suffix`, first honour an existing destination module verbatim;
 * otherwise accept the legacy `<module>.<suffix>` spelling.
 */
export function resolveDestination({ suggested, to, explicit, exists }) {
  const base = to || suggested;
  const inferred = /\.([a-z_][a-z0-9_']*)$/.exec(base)?.[1];
  if (explicit !== undefined) {
    if (to) {
      if (exists(base) || !inferred) {
        return { realDst: base, dst: `${base}.${explicit}`, sublemma: explicit };
      }
      const stripped = base.slice(0, -inferred.length - 1);
      if (exists(stripped)) {
        return { realDst: stripped, dst: `${stripped}.${explicit}`, sublemma: explicit };
      }
      return { realDst: base, dst: `${base}.${explicit}`, sublemma: explicit };
    }
    return { realDst: base, dst: `${base}.${explicit}`, sublemma: explicit };
  }
  const realDst = inferred ? base.slice(0, -inferred.length - 1) : base;
  return { realDst, dst: base, sublemma: inferred };
}

/**
 * A trailing lowercase component names a sublemma when `<module>.lean` is absent
 * and the parent file declares that `private lemma`. A real `<module>.lean` wins.
 */
function locatePublishedSource(published, leanFile) {
  const libs = process.env.LEAN_LIB ? [process.env.LEAN_LIB] : ['Lemma', 'Theorem'];
  for (const lib of libs) {
    const srcFile = leanFile(lib, published);
    if (isFile(srcFile)) return { lib, srcFile, module: published, lemma: 'main' };
  }
  const suffix = /\.([a-z_][a-z0-9_']*)$/.exec(published)?.[1];
  if (!suffix || suffix === 'main') return null;
  const parent = published.slice(0, -(suffix.length + 1));
  for (const lib of libs) {
    const srcFile = leanFile(lib, parent);
    if (!isFile(srcFile)) continue;
    const text = fs.readFileSync(srcFile, 'utf8');
    if (lines(text).some((line) => privateLemma(suffix).test(line))) {
      return { lib, srcFile, module: parent, lemma: suffix };
    }
  }
  return null;
}

export function pruneDestination(source, module, dryRun) {
  if (dryRun) {
    // Compile-verified pruning spawns `lake env lean` for every candidate
    // header; a preview must not hold `/tmp/lean-build.lock` or write probes.
    console.log('dry-run: skipping compile-based import pruning for ' + module);
    return source;
  }
  const result = minimizeImportsCompiled(source, { module });
  if (!result.verified) console.warn('warning: could not verify ' + module + ', keeping its imports');
  if (result.pruned) console.log('pruning ' + module + ': ' + result.removed.join(', '));
  return result.source;
}

function renameModule(from, to, options = {}) {
  const explicit = options.suffix;
  if (explicit !== undefined) validateSuffix(explicit);
  const directories = searchRoots.filter((dir) => fs.statSync(dir, { throwIfNoEntry: false })?.isDirectory());
  if (!directories.length) throw new Error('no search directories found');
  const publishedSrc = normalize(from);
  const leanFile = (lib, mod) => path.join(lib, mod.replaceAll('.', '/') + '.lean');
  const located = locatePublishedSource(publishedSrc, leanFile);
  if (!located) throw new Error('no Lemma or Theorem file for ' + publishedSrc);
  const { lib, srcFile, lemma: srcLemma } = located;
  const src = located.module;
  if (!isFile(srcFile)) throw new Error(srcFile + ' does not exist');
  const source = fs.readFileSync(srcFile, 'utf8');
  const parsedSource = source.replace(/\r\n/g, '\n');
  let ast;
  const sourceAst = () => {
    if (ast === undefined) ast = compileLemmaSource(parsedSource);
    return ast;
  };
  // No destination: use the path lemmaPath would suggest for this file.
  const toModule = to === undefined ? undefined : normalize(to);
  const suggested = normalize(toModule ?? suggestExpressionPath(srcFile, undefined, { source: parsedSource, ast: sourceAst() }).path);
  const destinationFileFor = (module) => leanFile(lib, module);
  const resolved = resolveDestination({
    suggested,
    to: toModule,
    explicit,
    exists: (module) => isFile(destinationFileFor(module)),
  });
  const { realDst } = resolved;
  const { sublemma } = resolved;
  const dst = resolved.dst;
  console.log('src =', src);
  if (sublemma) {
    console.log('sublemma =', sublemma);
    console.log('real_dst =', realDst);
  }
  const dstFile = leanFile(lib, realDst);
  console.log('srcFile =', srcFile);
  console.log('dstFile =', dstFile);
  const sameFile = srcFile === dstFile;
  const dstLemma = sublemma ?? 'main';
  if (srcLemma !== 'main' && realDst !== src) {
    throw new Error(publishedSrc + ' is a sublemma of ' + src + '; rename it inside that file');
  }
  if (sameFile && srcLemma === dstLemma) throw new Error(dstFile + ' is the source file');
  const destinationExists = isFile(dstFile);
  if (explicit !== undefined && !destinationExists) {
    throw new Error('--suffix requires an existing destination file');
  }
  if (!sublemma && destinationExists && !sameFile) {
    throw missingSuffixError({ src, realDst, dstFile });
  }
  console.log('dst =', dst);

  if (sameFile) {
    // Rename one private lemma inside this file. Do not create `<Module>/<lemma>.lean`.
    const hasFrom = lines(source).some((line) => privateLemma(srcLemma).test(line));
    const hasTo = lines(source).some((line) => privateLemma(dstLemma).test(line));
    if (!hasFrom) {
      const already = hasTo ? ' (private lemma ' + dstLemma + ' is already in this file)' : '';
      throw new Error(srcFile + ' has no private lemma ' + srcLemma + ' to rename to ' + dstLemma + already);
    }
    if (hasTo) throw sublemmaCollisionError({ dstFile, sublemma: dstLemma, src, realDst });
  } else if (sublemma) {
    const named = privateLemma(sublemma);
    const hasMain = lines(source).some((line) => privateLemma('main').test(line));
    const hasName = lines(source).some((line) => named.test(line));
    if (!hasMain && !hasName) {
      throw new Error(srcFile + ' has no private lemma main (or ' + sublemma + ') to merge as sublemma');
    }
    // Before mkdir, writes, builds, MySQL or the rename log.
    if (destinationExists && lines(fs.readFileSync(dstFile, 'utf8')).some((line) => named.test(line))) {
      throw sublemmaCollisionError({ dstFile, sublemma, src, realDst });
    }
  }

  const created = /^-- created on[^\S\r\n]*(\d{4}-\d\d-\d\d)\r?$/m.exec(source)?.[1];
  const now = new Date();
  const today = [now.getFullYear(), now.getMonth() + 1, now.getDate()].map(datePart).join('-');
  const srcEcho = srcFile.replace(/\.lean$/, '.echo.lean');
  const dstEcho = dstFile.replace(/\.lean$/, '.echo.lean');
  const moveEcho = !sublemma && isFile(srcEcho);
  if (!sublemma && moveEcho && isFile(dstEcho)) throw new Error(dstEcho + ' already exists');

  const [srcPackage] = src.split('.');
  const [dstPackage] = dst.split('.');
  const shortName = (module) => module.includes('.') ? module.slice(module.indexOf('.') + 1) : module;
  const srcShort = shortName(src);
  const dstShort = shortName(dst);
  const rewrite = sameFile
    ? makeInPlaceRewriter({
      module: src,
      fromLemma: srcLemma,
      toLemma: dstLemma,
      moduleShort: srcShort,
      srcPackage,
    })
    : makeRewriter({ src, realDst, dst, sublemma, srcShort, dstShort, srcPackage, dstPackage, source, ast });
  const skipBuild = process.env.LEMMA_MOVE_SKIP_BUILD === '1';
  // `LEMMA_MOVE_SKIP_BUILD=1` skips build verification and the rename log.
  // `LEMMA_MOVE_LOG_RENAME=1` records the move anyway, marked `skipBuild` in
  // the note column so unverified renames stay distinguishable.
  const logSkippedBuild = skipBuild && process.env.LEMMA_MOVE_LOG_RENAME === '1';
  const mergedSource = sublemma && !sameFile
    ? mergeSource(source, destinationExists ? fs.readFileSync(dstFile, 'utf8') : undefined, sublemma, today, { realDst })
    : null;

  // Discover affected callers before mutation so their pre-operation build can
  // serve as the baseline for tolerating existing failures.
  const changes = [];
  const affectedFiles = new Set();
  const destinationImport = new RegExp('^import Lemma\\.' + escapeRegex(realDst) + '\\b', 'm');
  for (const directory of directories) {
    for (const file of leanFiles(directory)) {
      if (file === srcFile || file === dstFile) continue;
      const original = fs.readFileSync(file, 'utf8');
      const content = rewrite(original, file);
      if (content !== original) {
        changes.push({ file, original, content });
        affectedFiles.add(file);
      } else if (destinationExists && destinationImport.test(original)) {
        // Adding a sublemma changes the destination olean; re-elaborate its
        // direct importers even when their source text does not change.
        affectedFiles.add(file);
      }
    }
  }
  const callerTargets = [...new Set([...affectedFiles].map((file) => lakeTarget(file)).filter(Boolean))];
  const dstTarget = lakeTarget(dstFile);
  const planDestination = text => {
    const rewritten = rewrite(text, dstFile);
    return sameFile ? rewritten : pruneDestination(rewritten, lib + '.' + realDst, options.dryRun);
  };
  if (options.dryRun) {
    const preview = sameFile ? renamePrivateLemma(source, srcLemma, dstLemma, today) : mergedSource ?? source;
    const planned = planDestination(preview);
    console.log('dry-run: ' + src + ' -> ' + dst);
    if (mergedSource) {
      const exports = exportedPathDeclarations(compileLemmaSource(planned));
      for (const suffix of exportedPathDeclarations(sourceAst()).keys()) {
        const target = suffix || '.' + sublemma;
        if (!exports.has(target)) throw new Error('Missing merged export ' + target);
        console.log(src + suffix + ' -> ' + realDst + target);
      }
    }
    for (const change of changes) console.log('would update', change.file);
    return;
  }
  const fileBackups = new Map();
  const remember = (file) => {
    if (!fileBackups.has(file)) fileBackups.set(file, isFile(file) ? fs.readFileSync(file) : null);
  };
  for (const file of [srcFile, srcEcho, dstFile, dstEcho, ...changes.map((change) => change.file)]) remember(file);
  const stems = [artifactStem(lib, src), artifactStem(lib, realDst)];
  for (const target of callerTargets) {
    const dot = target.indexOf('.');
    stems.push(artifactStem(target.slice(0, dot), target.slice(dot + 1)));
  }
  // Snapshot before the baseline builds too, so rollback restores the exact
  // pre-command artifacts rather than those rebuilt during validation.
  const artifacts = skipBuild ? { restore() {}, discard() {} } : snapshotArtifacts([...new Set(stems)]);
  activeTransaction = { files: fileBackups, artifacts };

  const baseline = new Map();
  const baselineTargets = [...new Set([
    ...(destinationExists && dstTarget ? [dstTarget] : []),
    ...callerTargets,
    ...(src !== realDst && lakeTarget(srcFile) ? [lakeTarget(srcFile)] : []),
  ])];
  if (!skipBuild) for (const target of baselineTargets) {
    try {
      const result = lakeBuild(target);
      baseline.set(target, result);
      if (!result.ok) {
        console.warn(`warning: pre-operation build of ${target} already fails; identical errors will be tolerated`);
      }
    } catch (error) {
      rollbackActiveTransaction();
      throw error;
    }
  }

  try {
    const parent = path.dirname(dstFile);
    console.log('mkdir -p', parent);
    fs.mkdirSync(parent, { recursive: true });
    if (sameFile) {
      console.log('rename private lemma ' + srcLemma + ' -> private lemma ' + dstLemma + ' in ' + srcFile);
      fs.writeFileSync(srcFile, renamePrivateLemma(source, srcLemma, dstLemma, today));
    } else if (sublemma) {
      console.log((destinationExists ? 'merge ' + srcFile + ' -> ' + dstFile : 'create ' + dstFile + ' from ' + srcFile) +
        ' as private lemma ' + sublemma);
      fs.writeFileSync(dstFile, mergedSource, { flag: destinationExists ? 'w' : 'wx' });
      console.log('rm', srcFile);
      fs.unlinkSync(srcFile);
      if (isFile(srcEcho)) {
        console.log('rm', srcEcho);
        fs.unlinkSync(srcEcho);
      }
    } else {
      console.log('mv', srcFile, dstFile);
      fs.renameSync(srcFile, dstFile);
      if (moveEcho) {
        console.log('mv', srcEcho, dstEcho);
        fs.renameSync(srcEcho, dstEcho);
      }
    }
    if (!skipBuild) removeArtifacts([artifactStem(lib, src)]);

    if (sameFile) {
      console.log('rewrite published name ' + publishedName(src, srcLemma) + ' -> ' + publishedName(src, dstLemma) + ' (imports unchanged)');
    }
    else if (sublemma) console.log('rewrite imports Lemma.' + escapeRegex(src) + ' -> Lemma.' + realDst + ' (dedupe)');
    for (const { file, content } of changes) fs.writeFileSync(file, content);
    // Rewrite self-references inside the merged file against its new content.
    if (isFile(dstFile)) {
      const merged = fs.readFileSync(dstFile, 'utf8');
      const rewritten = planDestination(merged);
      if (rewritten !== merged) fs.writeFileSync(dstFile, rewritten);
    }

    const postTargets = [...new Set([...(dstTarget ? [dstTarget] : []), ...callerTargets])];
    const moved = { from: srcFile, to: dstFile, fromModule: src, toModule: dst };
    if (!skipBuild) for (const target of postTargets) {
      const result = lakeBuild(target);
      if (result.ok) continue;
      const oldErrors = new Map();
      for (const [oldTarget, oldResult] of baseline) {
        if (!oldResult || oldResult.ok) continue;
        for (const [error, count] of errorFingerprints(oldResult.output, moved)) {
          oldErrors.set(error, Math.max(oldErrors.get(error) ?? 0, count));
        }
      }
      const afterErrors = errorFingerprints(result.output, moved);
      const novel = novelErrors(afterErrors, oldErrors);
      if (novel.length || afterErrors.size === 0) {
        throw new Error(`build failed for ${target}${novel.length ? ' with new errors' : ''}:\n${result.output}`);
      }
      console.warn(`warning: ${target} still has only its pre-existing build errors`);
    }
    activeTransaction = null;
    artifacts.discard();
  } catch (error) {
    rollbackActiveTransaction();
    throw error;
  }

  if (!sameFile) updateMysql(src, realDst, sublemma, lib === 'Lemma'
    ? importEntries(fs.readFileSync(dstFile, 'utf8')).map(e => e.module) : undefined);
  else retireGeneratedAliasMysql(publishedName(src, srcLemma), publishedName(src, dstLemma));
  if (!skipBuild || logSkippedBuild) {
    logRename(src, realDst, dst, sublemma, now, today, skipBuild ? 'skipBuild' : '');
  }

  if (created && created < '2024-07-01') {
    console.warn('warning: ' + srcFile + ': -- created on ' + created + ' is earlier than 2024-07-01');
    console.warn('@py: ' + srcFile + ' was renamed to ' + dstFile + '; follow py/AGENTS.md (ps1/run.ps1 -> http://localhost:8080/py/ -> commit and push), don not modify proof code.');
  }
}

// Only replace complete names. A longer alias (e.g. old.upper.tf) may
// still point to a different sibling. Leave comments and strings intact.
function referencePattern(...names) {
  return new RegExp(String.raw`(?<![.\p{L}\p{N}_'!?])(?:${names.map(escapeRegex).join('|')})(?![.\p{L}\p{N}_'!?])`, 'gu');
}

export function rewritePublished(text, oldName, newName, localName) {
  const [section, ...tail] = oldName.split('.');
  const names = [oldName];
  if (new RegExp(String.raw`^\s*open\s+(?:[\w.]+\s+)*${escapeRegex(section)}\b`, 'mu').test(text))
    names.push(tail.join('.'));
  if (localName) names.push(localName);
  const references = referencePattern(...names);
  return mapLeanCode(text, code => code.replace(references, newName));
}

// Work backwards so dependencies of an included helper are considered too.
// Keep the originals in place for other declarations in the old module.
function proofSupport(source, rows, nodes, index, block) {
  const helpers = [];
  for (let i = index - 1; i >= 0; i--) {
    const node = nodes[i];
    const line = rows[node.line - 1] ?? '';
    const tactic = /^local macro\s+"([^"]+)"/.exec(line);
    const name = tactic?.[1] ?? (/^(?:noncomputable )?private (?:lemma|theorem|def|abbrev) /.test(line)
      ? declarationName(node) : null);
    if (!name || !referencePattern(name).test(block)) continue;
    let end = nextSiblingLine(nodes, i, rows);
    if (tactic) {
      end = node.line + 1;
      while (end <= rows.length && /^(?:\s|$)/.test(rows[end - 1])) end++;
    }
    const helper = extractDefBlock(source, node.line, precedingDocLine(nodes, i), end).block;
    helpers.unshift(helper);
    block += '\n' + helper;
  }
  return helpers;
}

/** Ordinary lemmas keep their names. Published siblings become main or a requested suffix. */
export function planLemmaExtraction(file, name, original = fs.readFileSync(file, 'utf8'), suffix) {
  const source = original.replace(/\r\n/g, '\n');
  const rows = source.split('\n');
  // Use a complete parse for edits. The path classifier's fallback can truncate proofs.
  const ast = compile(source);
  const nodes = ast.args;
  const matches = nodes.filter(node => {
    const decl = unwrappedCommand(node);
    return nodeType(decl) === 'LeanLemma' && declarationName(decl) === name;
  });
  if (matches.length !== 1) throw new Error(`Expected one lemma named ${name}, found ${matches.length}`);
  const index = nodes.indexOf(matches[0]);
  const decl = unwrappedCommand(matches[0]);
  const published = decl.attribute && hasAttribute(decl.attribute);
  if (published && name === 'main') throw new Error('Use whole-module move for main');
  if (suffix && !published) throw new Error('--suffix requires a published lemma');
  const { startIdx, endIdx, block } = extractDefBlock(source, matches[0].line,
    precedingDocLine(nodes, index), nextSiblingLine(nodes, index, rows));
  if (!published && /^\s*(?:@\[.*?\]\s*)?private\s+lemma\b/m.test(block))
    throw new Error('Cannot re-export a private lemma');
  const imports = [], scopes = [[]], ends = [];
  // Replay active commands in order. Multiline variable continuations can
  // be separate AST nodes, so retain the original indented lines as well.
  let through = 0;
  for (const node of nodes.slice(0, index)) {
    if (node.line <= through || node.localCommand) continue;
    const kind = nodeType(node);
    if (kind === 'LeanEnd') {
      if (scopes.length > 1) {
        scopes.pop();
        ends.pop();
      }
      continue;
    }
    const line = rows[node.line - 1] ?? '';
    if (kind === 'LeanImport') {
      imports.push(line);
      continue;
    }
    const scope = kind === 'LeanNamespace' || kind === 'LeanSection';
    if (!scope && !/^\s*(?:variables?|universes?|open|set_option|include|omit|attribute)\b/.test(line)) continue;
    through = node.line;
    while (through < startIdx && /^\s+\S/.test(rows[through]) &&
      rows[through].search(/\S/) > line.search(/\S/)) through++;
    const command = rows.slice(node.line - 1, through).join('\n');
    if (scope) {
      scopes.push([]);
      const scopeName = /\b(?:namespace|section)\s+([^\s-]+)/.exec(line)?.[1];
      ends.push(scopeName ? 'end ' + scopeName : 'end');
    }
    scopes.at(-1).push(command);
  }
  const context = scopes.flat();
  const legacy = published && !/^\s*module\s*$/m.test(source);
  if (!legacy && !context.some(s => /\bpublic\s+(?:noncomputable\s+)?section\b/.test(s)))
    context.unshift('public section');
  const suggested = suggestExpressionPath(file, name, { source, ast: { args: [decl] } }).path;
  if (!suggested || suggested.split('.').some(part => !part || /[\\/]/.test(part)))
    throw new Error('Invalid lemma path');
  const relative = 'Lemma/' + suggested.replaceAll('.', '/') + '.lean';
  const remaining = collapseBlankRun([...rows.slice(0, startIdx), ...rows.slice(endIdx)], startIdx).join('\n');
  const moduleSource = /^\s*module\s*$/m.test(source);
  let updated = ensureImport(remaining, 'Lemma.' + suggested, moduleSource);
  let body = block;
  let oldName, newName;
  const helpers = published ? proofSupport(source, rows, nodes, index, block) : [];
  if (published) {
    oldName = publishedName(normalize(file), name);
    newName = publishedName(suggested, suffix || 'main');
    body = block.replace(new RegExp('(^|\\s)private\\s+lemma\\s+' + escapeRegex(name) + '(?=\\s|:)', 'm'),
      '$1private lemma ' + (suffix || 'main'));
    if (body === block) throw new Error('Cannot safely rename published declaration');
    updated = rewritePublished(updated, oldName, newName, name);
  }
  const header = [...(legacy ? [] : ['module']), ...imports, ...context].join('\n');
  const target = [header, '', '', [...helpers, body].join('\n\n'), ...ends.reverse(), ''].join('\n');
  return { relative, target, updated, oldName, newName, header, helpers, body };
}

export function mergePublished(existing, plan, suffix) {
  const ast = compile(existing);
  if (!exportedPathDeclarations(ast).has('')) throw new Error('Destination has no @[path] main');
  if (ast.args.some(n => declarationName(n) === suffix)) throw new Error(`Destination already declares ${suffix}`);
  // Merge only into a compatible module. A second extraction can share the
  // exact private helpers and local tactics installed by the first one.
  // The first extraction may have pruned imports needed only by this sibling.
  // Compare scopes independently and re-prune the combined header.
  const self = 'Lemma.' + normalize(plan.relative);
  const split = text => {
    const lines = text.split('\n');
    const start = lines[0] === 'module' ? 1 : 0;
    const imports = [];
    for (const entry of importEntries(text)) {
      if (entry.index !== start + imports.length) break;
      imports.push(entry);
    }
    return { start, imports, rest: lines.slice(start + imports.length).join('\n') };
  };
  const before = split(existing), incoming = split(plan.header);
  if (before.start !== incoming.start || (incoming.rest && !before.rest.startsWith(incoming.rest + '\n')) ||
      (!incoming.rest && !before.rest.startsWith('\n')) || /^end\b/m.test(existing))
    throw new Error('Destination has incompatible imports or scopes');
  const seen = new Set(before.imports.map(importKey));
  const missing = incoming.imports.filter(e => e.module !== self && !seen.has(importKey(e)));
  if (missing.length) {
    const lines = existing.split('\n');
    lines.splice(before.start + before.imports.length, 0, ...missing.map(e => e.line));
    existing = lines.join('\n');
  }
  const added = [...plan.helpers.filter(h => !existing.includes(h)), plan.body].join('\n\n');
  const at = existing.search(/^-- (?:created|updated) on /m);
  return at < 0 ? existing.trimEnd() + '\n\n' + added + '\n'
    : existing.slice(0, at).trimEnd() + '\n\n' + added + '\n\n\n' + existing.slice(at);
}

function publishedCallers(plan, file, dest) {
  const changes = new Map();
  const short = plan.oldName.slice(plan.oldName.indexOf('.') + 1);
  const found = spawnSync('git', ['grep', '--untracked', '-l', '-z', '-F', '-e', short, '--',
    ...searchRoots.map(dir => dir + '/**/*.lean'), ':(exclude)*.echo.lean'], { cwd: root, encoding: 'utf8' });
  if (found.status !== 0 && found.status !== 1) throw new Error(found.error?.message || found.stderr);
  for (const rel of found.stdout.split('\0').filter(Boolean)) {
    const caller = path.join(root, rel);
    if (caller === file || caller === dest || caller.endsWith('.echo.lean')) continue;
    const original = fs.readFileSync(caller, 'utf8');
    const rewritten = rewritePublished(original, plan.oldName, plan.newName);
    if (rewritten !== original)
      changes.set(caller, ensureImport(rewritten, 'Lemma.' + normalize(plan.relative)));
  }
  return changes;
}

export function applyExtraction(changes, build, expected = new Map()) {
  const originals = new Map();
  try {
    for (const [file, text] of changes) {
      const before = isFile(file) ? fs.readFileSync(file) : null;
      if (expected.has(file) && (before?.toString('utf8') ?? null) !== expected.get(file))
        throw new Error(`File changed during extraction: ${file}`);
      fs.mkdirSync(path.dirname(file), { recursive: true });
      if (before === null) fs.writeFileSync(file, text, { flag: 'wx' });
      originals.set(file, before);
      if (before !== null) fs.writeFileSync(file, text);
    }
    build();
  } catch (error) {
    for (const [file, before] of originals) {
      if (before === null) fs.unlinkSync(file);
      else fs.writeFileSync(file, before);
    }
    throw error;
  }
}

function extractLemmaFile(from, name, dryRun, suffix) {
  const file = path.resolve(from);
  const module = lakeTarget(file);
  if (!module || !file.endsWith('.lean')) throw new Error('Expected a repository Lean source file');
  const original = fs.readFileSync(file, 'utf8');
  const plan = planLemmaExtraction(file, name, original, suffix);
  const { relative, updated, newName } = plan;
  const dest = path.join(root, relative);
  if (dest === file) throw new Error('Destination equals source');
  if (!suffix && fs.existsSync(dest)) throw new Error(`${relative} already exists`);
  if (suffix && !isFile(dest)) throw new Error('--suffix requires an existing destination');
  const existing = suffix ? fs.readFileSync(dest, 'utf8') : null;
  const target = pruneDestination(suffix ? mergePublished(existing, plan, suffix) : plan.target,
    relative.slice(0, -5).replaceAll('/', '.'), dryRun);
  console.log(`${dryRun ? 'dry-run: ' : ''}${name} -> ${newName ? newName + ' as ' + (suffix || 'main') : relative}`);
  if (dryRun) return;
  const callers = newName ? publishedCallers(plan, file, dest) : new Map();
  const changes = new Map([[dest, target], [file, updated], ...callers]);
  applyExtraction(changes, () => {
    for (const mod of [module, ...Array.from(callers.keys(), lakeTarget)]) {
      const result = lakeBuild(mod);
      if (!result.ok) throw new Error(result.output);
    }
  }, new Map([[dest, existing], [file, original]]));
}

export function main(argv = process.argv.slice(2)) {
  const { from, to, suffix, lemma, dryRun } = parseArgs(argv);
  if (lemma) return extractLemmaFile(from, lemma, dryRun, suffix);
  if (!from) throw new Error('usage: node scripts/lemmaMove.js <source> [<destination>] [--suffix <semantic_name>]');
  renameModule(from, to, { suffix, dryRun });
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  try {
    main();
  } catch (error) {
    console.error('error: ' + error.message);
    process.exitCode = 1;
  }
}

