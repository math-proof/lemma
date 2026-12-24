#!/usr/bin/env node
/** Generate and verify attribute docstrings for a Lemma .lean file. */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { createInterface } from 'node:readline';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { docstringMathWarnings } from './docstring/docstringMath.js';
import { collectDocstringLinkWarnings } from './docstring/docstringLinks.js';
import { parseAst } from './lint/astRules.js';

const ROOT = path.dirname(path.dirname(fs.realpathSync(fileURLToPath(import.meta.url))));
const GENERATOR = path.join(ROOT, 'Def', 'Tactic', 'Attr', 'AttrDocstringGen.lean');
const AND_HEADS = new Set(['mp', 'mpr', 'mp.comm', 'mpr.comm']);
const CUSTOM_ATTR_HEADS = new Set([
  'path', 'comm', 'mp', 'mpr', 'mp.comm', 'mpr.comm', 'comm.is', 'is.comm',
  'mt', 'mp.mt', 'mpr.mt', 'Or.inl', 'Or.inr', 'mpr.left', 'mpr.right',
  'mp.left', 'mp.right', 'And.left', 'And.right', 'fin', 'fin.comm', 'fin.mp',
  'fin.mpr', 'val', 'Fun', 'Fun.comm', 'Fun.mp', 'Fun.mpr', 'subst', 'cast',
  'cast.fin', 'cast.Fun', ...Array.from(AND_HEADS, head => head + ' and'),
]);
const MAIN_ATTR = /@\[path,\s*([^\]]+)\]\s*\nprivate lemma main\b/;
const GENERATED_SECTION = /^[ \t]*(?:attribute generated:|\| attributes \| lemma \|)[ \t]*$/m;
const LINE_BREAK = /\r\n|[\n\r\v\f\x1c-\x1e\x85\u2028\u2029]/u;
const normalizeNewlines = text => text.replace(/\r\n?/g, '\n');
const relativePath = file => path.relative(ROOT, file).split(path.sep).join('/');
const LOCAL_WRAPPER = /^(?:set_option|open|variable|include|omit|universe)\b.*\bin$/;

function localWrapperGap(text) {
  const line = text.slice(text.lastIndexOf('\n') + 1).trimEnd();
  return LOCAL_WRAPPER.test(line) ? '\n' : null;
}

function parseAttributes(blob) {
  const parts = blob.split(',').map(part => part.trim());
  const tokens = [];
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i];
    if (AND_HEADS.has(part) && parts[i + 1] === 'and') {
      tokens.push(part + ' and');
      i++;
    } else {
      tokens.push(part);
    }
  }
  return tokens;
}

function attrHead(token) {
  if (token.endsWith(' and') && AND_HEADS.has(token.slice(0, -4))) return token;
  const head = token.split(/\s+/)[0];
  return head.startsWith('«') && head.endsWith('»') ? head.slice(1, -1) : head;
}

function runLake(args) {
  const result = spawnSync('lake', args, {
    cwd: ROOT,
    env: { ...process.env, LEAN_NUM_THREADS: '2' },
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    windowsHide: true,
  });
  if (result.error) throw result.error;
  return {
    ok: result.status === 0,
    stdout: normalizeNewlines(result.stdout),
    stderr: normalizeNewlines(result.stderr),
  };
}

function generate(rel, attrs) {
  const args = ['env', 'lean', '-j', '2', '--run', GENERATOR, rel, ...attrs];
  const { ok, stdout, stderr } = runLake(args);
  if (!ok) {
    throw new Error('AttrDocstringGen failed:\ncommand: lake ' + args.join(' ') +
      '\nstdout:\n' + stdout + '\nstderr:\n' + stderr);
  }
  const doc = stdout.trim();
  if (!doc.startsWith('/--')) throw new Error('unexpected AttrDocstringGen output:\n' + doc);
  return doc;
}

export function generatedPathSyncSql(names, sourceModule, canonicalPath, exists = name =>
  fs.existsSync(path.join(ROOT, 'Lemma', name.replaceAll('.', '/') + '.lean'))) {
  const targets = [...new Set(names)].filter(name =>
    name !== sourceModule && name !== canonicalPath && !exists(name));
  const sqlText = value => `CONVERT(X'${Buffer.from(value, 'utf8').toString('hex')}' USING utf8mb4)`;
  const pathSql = sqlText(canonicalPath);
  const statements = [];
  if (targets.length) {
    const rows = targets.map(name =>
      `(${sqlText(name)}, '[]', NULL, '[]', '[]', JSON_OBJECT('error', JSON_ARRAY(), 'attributeGenerated', CAST('true' AS JSON), 'path', ${pathSql}), '[]')`);
    statements.push('INSERT INTO lemma (module, imports, header, declaration, lemma, meta, date) VALUES\n' +
      rows.join(',\n') +
      `\nON DUPLICATE KEY UPDATE meta = JSON_SET(IFNULL(meta, '{}'), '$.attributeGenerated', CAST('true' AS JSON), '$.path', ${pathSql});`);
  }
  const keep = targets.length ? ` AND module NOT IN (${targets.map(sqlText).join(', ')})` : '';
  statements.push(
    `DELETE FROM lemma WHERE COALESCE(JSON_UNQUOTE(JSON_EXTRACT(meta, '$.attributeGenerated')), '') = 'true'` +
    ` AND JSON_UNQUOTE(JSON_EXTRACT(meta, '$.path')) = ${pathSql}${keep};`,
  );
  return { targets, sql: 'START TRANSACTION;\n' + statements.join('\n') + '\nCOMMIT;\n' };
}

function syncGeneratedPaths(names, sourceModule, canonicalPath) {
  const { targets, sql } = generatedPathSyncSql(names, sourceModule, canonicalPath);
  const result = spawnSync('mysql', [
    '--port=' + (process.env.MYSQL_PORT || '3306'), '--default-character-set=utf8mb4', '-D', 'axiom',
  ], { cwd: ROOT, input: sql, encoding: 'utf8', windowsHide: true });
  if (result.error) throw result.error;
  if (result.status !== 0) throw new Error('Could not sync generated lemma paths: ' + result.stderr.trim());
  console.log('synced ' + targets.length + ' generated lemma path(s) to MySQL');
}

function checkNames(module, names) {
  if (!names.length) return [];
  const scratch = path.join(ROOT, 'tmp');
  fs.mkdirSync(scratch, { recursive: true });
  const dir = fs.mkdtempSync(path.join(scratch, 'docstring-'));
  const file = path.join(dir, 'check.lean');
  const failures = [];
  try {
    for (const name of names) {
      fs.writeFileSync(file, 'import ' + module + '\n\n#check ' + name + '\n', 'utf8');
      const { ok, stdout, stderr } = runLake(['env', 'lean', '-j', '2', relativePath(file)]);
      if (!ok) {
        const detail = (stdout + stderr).trim();
        failures.push(detail ? name + ': ' + detail : name);
      }
    }
  } finally {
    fs.rmSync(file, { force: true });
    fs.rmdirSync(dir);
  }
  return failures;
}

export function replaceDocstring(content, index, doc) {
  const before = content.slice(0, index).trimEnd();
  const after = content.slice(index);
  if (before.endsWith('-/')) {
    // Walk back across any nested block comments to find the adjacent comment.
    const delimiters = [...before.matchAll(/\/-|\-\//g)];
    let depth = 0;
    for (const delimiter of delimiters.reverse()) {
      if (delimiter[0] === '-/') {
        depth++;
      } else if (--depth === 0) {
        const start = delimiter.index;
        if (!before.startsWith('/--', start)) break;
        const body = before.slice(start + 3, -2);
        const generated = GENERATED_SECTION.exec(body);
        const prose = (generated ? body.slice(0, generated.index) : body).trimEnd();
        const replacement = prose.trim()
          ? '/--' + prose + '\n' + doc.slice(3).trimStart()
          : doc;
        const prefix = content.slice(0, start);
        const gap = localWrapperGap(prefix.trimEnd());
        const beforeDoc = gap ? prefix.trimEnd() + gap : prefix;
        return beforeDoc + replacement + '\n' + after;
      }
    }
  }
  return before + (localWrapperGap(before) ?? '\n\n\n') + doc + '\n' + after;
}

function updateDocstring(content, rel, options) {
  if (!rel.startsWith('Lemma/') || !rel.endsWith('.lean')) {
    throw new Error('expected a Lemma/*.lean path, got ' + rel);
  }
  const module = rel.slice(0, -5).replaceAll('/', '.');
  const main = MAIN_ATTR.exec(content);
  if (!main) return null;

  const tokens = parseAttributes(main[1]);
  const attrs = tokens.filter(token => token !== 'path' && CUSTOM_ATTR_HEADS.has(attrHead(token)));
  if (!attrs.length && !tokens.includes('path')) {
    throw new Error('no custom attributes found in @[path, ' + main[1] + ']');
  }

  console.log('building ' + rel + ' ...');
  const build = runLake(['build', module]);
  if (!build.ok) throw new Error('failed to build ' + module + ':\n' + build.stdout + '\n' + build.stderr);

  const doc = generate(rel, attrs);
  const links = [...doc.matchAll(/^- \[([^\]]+)\]\(\?lemma=([^\r\n]+)\)$/gm)];
  const canonicalPath = links.find(([, label]) => label === 'path')?.[2];
  if (!canonicalPath) throw new Error('AttrDocstringGen returned no [path] link for ' + rel);
  const names = links.map(([, , name]) => name);
  console.log('generated docstring for ' + rel + ':');
  for (const line of doc.split(LINE_BREAK)) {
    if (line.startsWith('- ')) console.log('  ' + line.trim());
  }
  console.log('checking generated lemma names ...');
  const failures = checkNames(module, names);
  if (failures.length) throw new Error('#check failed for:\n  ' + failures.join('\n  '));
  console.log('ok: #check passed for ' + names.length + ' name(s)');

  const updated = replaceDocstring(content, main.index, doc);
  const sourceModule = rel.replace(/^Lemma\//, '').slice(0, -5).replaceAll('/', '.');
  if (!options.has('--check-only') && !options.has('--dry-run')) {
    syncGeneratedPaths(names, sourceModule, canonicalPath);
  }
  if (updated === content && !options.has('--refresh')) {
    console.log('docstring unchanged: ' + rel);
    return null;
  }
  if (options.has('--check-only')) {
    console.log('check-only: would update docstring for ' + rel);
    return null;
  }
  if (options.has('--dry-run')) {
    console.log('dry-run: would update docstring for ' + rel);
    return null;
  }
  return updated;
}



function isDeclaration(node) {
  const name = node?.constructor?.name;
  return name === 'LeanDef' || name === 'LeanLemma' || name === 'LeanTheorem'
    || name === 'LeanAbbrev' || name === 'LeanInstance' || name === 'LeanOpaque';
}

function declarationName(node) {
  const assign = (node.args || []).find(child => child?.constructor?.name === 'LeanAssign');
  const lhs = assign?.lhs ?? assign?.args?.[0];
  const text = String(lhs ?? '').trim();
  const match = /^([^\s:({]+)/.exec(text);
  return match ? match[1] : '';
}

function isSkippableSibling(node) {
  const name = node?.constructor?.name;
  return !node || name === 'LeanCaret' || name === 'LeanLineComment' || name === 'LeanBlockComment';
}

/** Warn when `main` has no docstring but another definition does.
 *  Uses the shared lean.js tree from `parseAst`; does not scan the source text. */
export function mainDocstringWarnings(content, tree = undefined) {
  const ast = tree === undefined ? parseAst(content) : tree;
  if (!ast?.args) return [];
  const args = ast.args;
  let mainNode = null;
  let mainHasDoc = false;
  let otherHasDoc = false;
  let pendingDoc = false;
  for (const node of args) {
    if (node?.constructor?.name === 'LeanDocString') {
      pendingDoc = true;
      continue;
    }
    if (isSkippableSibling(node)) continue;
    if (isDeclaration(node)) {
      const name = declarationName(node);
      const isMain = (node.constructor.name === 'LeanLemma' || node.constructor.name === 'LeanTheorem') && name === 'main';
      if (isMain) {
        mainNode = node;
        if (pendingDoc) mainHasDoc = true;
      } else if (pendingDoc) {
        otherHasDoc = true;
      }
    }
    pendingDoc = false;
  }
  if (!mainNode || mainHasDoc || !otherHasDoc) return [];
  const line = mainNode._birthLine ?? mainNode.line ?? 1;
  return [{
    line,
    col: 1,
    message: 'please move docstring from one of the definitions to main that has no docstring.',
  }];
}

const OPTIONS = ['--help', '--dry-run', '--check-only', '--refresh'];
const program = path.basename(process.argv[1]);
const usage = 'usage: ' + program + ' [-h] [--dry-run] [--check-only] [--refresh] [lean_file]';

function argumentError(message) {
  console.error(usage + '\n' + program + ': error: ' + message);
  process.exitCode = 2;
}

async function main(args) {
  const options = new Set();
  const positional = [];
  const unknown = [];
  let endOfOptions = false;
  for (const arg of args) {
    if (!endOfOptions && arg === '--') {
      endOfOptions = true;
    } else if (!endOfOptions && /^-\D/.test(arg)) {
      const [flag] = arg.split('=');
      const matches = flag.startsWith('--') ? OPTIONS.filter(option => option.startsWith(flag)) : [];
      if (matches.length > 1) {
        return argumentError('ambiguous option: ' + arg + ' could match ' + matches.join(', '));
      }
      if (flag !== arg && (matches.length || flag === '-h')) {
        const option = matches[0] ?? flag;
        return argumentError('argument ' + option + ': ignored explicit argument ' +
          "'" + arg.slice(flag.length + 1) + "'");
      }
      if (arg === '-h' || matches[0] === '--help') {
        console.log(usage + '\n\nFormat a Lemma .lean file (attribute docstrings).\n\n' +
          'positional arguments:\n  lean_file     path to a Lemma .lean file (e.g.\n' +
          '                Lemma/Tensor/Lt0SumMul/of/GtSum_0/Ge_0/Gt_0.lean)\n\n' +
          'options:\n  -h, --help    show this help message and exit\n' +
          '  --dry-run     analyze and verify without writing the file or database\n' +
          '  --check-only  verify without writing the file or database\n' +
          '  --refresh     rewrite the docstring even if it already matches');
        return;
      }
      if (matches.length) options.add(matches[0]);
      else unknown.push(arg);
    } else if (positional.length) {
      unknown.push(arg);
    } else {
      positional.push(arg);
    }
  }
  if (unknown.length) return argumentError('unrecognized arguments: ' + unknown.join(' '));

  let [file] = positional;
  if (!file) {
    const input = createInterface({ input: process.stdin, output: process.stdout });
    process.stdout.write('Lean file path: ');
    try {
      for await (const line of input) {
        file = line.trim();
        break;
      }
    } finally {
      input.close();
    }
  }
  if (!file) return argumentError('no lean file provided');

  const candidate = path.resolve(ROOT, file);
  if (!fs.existsSync(candidate)) return argumentError('file not found: ' + candidate);
  const leanFile = fs.realpathSync(candidate);
  const rel = relativePath(leanFile);
  if (rel === '..' || rel.startsWith('../') || path.isAbsolute(rel)) {
    throw new Error(leanFile + ' is outside ' + ROOT);
  }
  const content = normalizeNewlines(fs.readFileSync(leanFile, 'utf8'));
  for (const { line, col, message } of docstringMathWarnings(content)) {
    console.warn(`warning:${line}:${col}: [docstring-math-delimiters] ${message}`);
  }
  const tree = parseAst(content, rel);
  for (const { line, col, message } of mainDocstringWarnings(content, tree)) {
    console.warn(`warning:${line}:${col}: [docstring-main-missing] ${message}`);
  }
  const updated = updateDocstring(content, rel, options);
  // Use the regenerated text after its generated paths have been synced.
  for (const [rule, line, col, message] of await collectDocstringLinkWarnings(updated ?? content)) {
    console.warn(`warning:${line}:${col}: [${rule}] ${message}`);
  }
  if (updated === null) {
    console.log('unchanged: ' + rel);
    console.log("  please don't add the markdown list manually yourself");
  } else {
    fs.writeFileSync(leanFile, updated, 'utf8');
    console.log('updated ' + rel);
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) {
  main(process.argv.slice(2)).catch(error => {
    console.error('ERROR: ' + error.message);
    process.exitCode = 1;
  });
}
