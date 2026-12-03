#!/usr/bin/env node
/** Generate and verify attribute docstrings for a Lemma .lean file. */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { createInterface } from 'node:readline';
import { fileURLToPath } from 'node:url';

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
const ATTR_DOCSTRING = /\/--\s*\n(?:\| attributes \| lemma \||attribute generated:).*?\n-\/\s*\n+(?=@\[path,\s*)/s;
const LINE_BREAK = /\r\n|[\n\r\v\f\x1c-\x1e\x85\u2028\u2029]/u;
const normalizeNewlines = text => text.replace(/\r\n?/g, '\n');
const relativePath = file => path.relative(ROOT, file).split(path.sep).join('/');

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
  const args = ['env', 'lean', '--run', GENERATOR, rel, ...attrs];
  const { ok, stdout, stderr } = runLake(args);
  if (!ok) {
    throw new Error('AttrDocstringGen failed:\ncommand: lake ' + args.join(' ') +
      '\nstdout:\n' + stdout + '\nstderr:\n' + stderr);
  }
  const doc = stdout.trim();
  if (!doc.startsWith('/--')) throw new Error('unexpected AttrDocstringGen output:\n' + doc);
  return doc;
}

function syncGeneratedPaths(names, sourceModule, canonicalPath) {
  const targets = [...new Set(names)].filter(name =>
    name !== sourceModule && name !== canonicalPath &&
    !fs.existsSync(path.join(ROOT, 'Lemma', name.replaceAll('.', '/') + '.lean')));
  if (!targets.length) return;
  const sqlText = value => `CONVERT(X'${Buffer.from(value, 'utf8').toString('hex')}' USING utf8mb4)`;
  const pathSql = sqlText(canonicalPath);
  const rows = targets.map(name =>
    `(${sqlText(name)}, '[]', '[]', '[]', '[]', '[]', JSON_OBJECT('error', JSON_ARRAY(), 'attributeGenerated', CAST('true' AS JSON), 'path', ${pathSql}), '[]')`);
  const sql = 'INSERT INTO lemma (module, imports, open, set_option, preamble, lemma, meta, date) VALUES\n' +
    rows.join(',\n') +
    `\nON DUPLICATE KEY UPDATE meta = JSON_SET(IFNULL(meta, '{}'), '$.attributeGenerated', CAST('true' AS JSON), '$.path', ${pathSql});\n`;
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
      const { ok, stdout, stderr } = runLake(['env', 'lean', relativePath(file)]);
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

function insertDocstring(content, index, doc) {
  let before = content.slice(0, index).replace(/\n+$/, '');
  const after = content.slice(index);
  if (before.endsWith('-/')) {
    before = before.slice(0, -2).replace(/\n+$/, '');
    const lines = doc.split(LINE_BREAK);
    if (lines[0]?.trim() === '/--') lines.shift();
    if (lines.at(-1)?.trim() === '-/') lines.pop();
    return before + '\n' + lines.join('\n') + '\n-/\n' + after;
  }
  return before + '\n\n\n' + doc + '\n' + after;
}

/**
 * `docstring.js` owns the attribute list; link targets are validated by
 * `scripts/lint.mjs` (`docstring-link-dangling`). Accept an existing target
 * that links this run's generated declaration, the source module, or an
 * attribute-generated name under the source module (how older docstrings link).
 */
function sameDocstring(existing, doc, sourceModule) {
  const lines = text => text.trim().split(LINE_BREAK).map(line => line.trim());
  const want = lines(doc);
  const have = lines(existing);
  if (have.length !== want.length) return false;
  const LINK = /^(- \[[^\]]*\]\(\?lemma=)([^\s)]*)(\))$/;
  return want.every((line, i) => {
    const w = LINK.exec(line);
    const h = LINK.exec(have[i]);
    if (!w || !h) return line === have[i];
    if (w[1] !== h[1]) return false;
    const target = h[2];
    return target === w[2] || target === sourceModule || target.startsWith(sourceModule + '.');
  });
}

function updateDocstring(content, rel, options) {
  if (!rel.startsWith('Lemma/') || !rel.endsWith('.lean')) {
    throw new Error('expected a Lemma/*.lean path, got ' + rel);
  }
  const module = rel.slice(0, -5).replaceAll('/', '.');
  let main = MAIN_ATTR.exec(content);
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

  const existing = ATTR_DOCSTRING.exec(content);
  const sourceModule = rel.replace(/^Lemma\//, '').slice(0, -5).replaceAll('/', '.');
  if (!options.has('--check-only') && !options.has('--dry-run')) {
    syncGeneratedPaths(names, sourceModule, canonicalPath);
  }
  if (existing && sameDocstring(existing[0], doc, sourceModule) && !options.has('--refresh')) {
    console.log('docstring unchanged: ' + rel);
    return null;
  }
  if (options.has('--check-only')) {
    console.log('check-only: would update docstring for ' + rel);
    return null;
  }
  if (existing) {
    content = content.slice(0, existing.index) + content.slice(existing.index + existing[0].length);
    main = MAIN_ATTR.exec(content);
    if (!main) throw new Error('lost @[path, ...] after removing docstring in ' + rel);
  }

  const updated = insertDocstring(content, main.index, doc);
  if (options.has('--dry-run')) {
    console.log('dry-run: would update docstring for ' + rel);
    return null;
  }
  return updated;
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
  const updated = updateDocstring(content, rel, options);
  if (updated === null) {
    console.log('unchanged: ' + rel);
    console.log("  please don't add the markdown list manually yourself");
  } else {
    fs.writeFileSync(leanFile, updated, 'utf8');
    console.log('updated ' + rel);
  }
}

main(process.argv.slice(2)).catch(error => {
  console.error('ERROR: ' + error.message);
  process.exitCode = 1;
});
