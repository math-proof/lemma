#!/usr/bin/env node
// node scripts/typeAt.js FILE.lean 'EXPRESSION' [--occurrence N]
import fs from 'node:fs';
import { spawnSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';
import { REPO_ROOT } from '../server/lean/modulePath.js';
import { moduleHeader } from './prune_import.js';

export function typeAt(file, expression, occurrence) {
  const source = fs.readFileSync(file, 'utf8');
  if (!expression?.trim()) throw Error('Select a nonempty expression');
  const { insertAt, legacy, imports } = moduleHeader(source);
  const matches = [];
  for (let i = insertAt; (i = source.indexOf(expression, i)) !== -1; i += expression.length)
    matches.push(i);
  if (!matches.length) throw Error('Expression not found after the imports');
  if (matches.length > 1 && occurrence == null)
    throw Error(`Found ${matches.length} matches. Select one with --occurrence N (starting at 1)`);
  const at = matches[(occurrence ?? 1) - 1];
  if (at == null) throw Error(`Expected an occurrence between 1 and ${matches.length}`);
  const moduleName = 'Syntax.Term.ModTypeAt';
  const header = imports.some(i => i.module === moduleName) ? '' :
    `\n${legacy ? '' : 'meta '}import ${moduleName}\n`;
  const input = source.slice(0, insertAt) + header + source.slice(insertAt, at) +
    '(typeAt%(' + expression + '))' + source.slice(at + expression.length);
  const run = spawnSync('./lake', ['env', 'lean', '--stdin'], {
    input, encoding: 'utf8', cwd: REPO_ROOT, maxBuffer: 32 * 1024 * 1024,
  });
  if (run.error) throw run.error;
  const results = run.stdout.split('\n').filter(line => line.startsWith('TYPE_AT '));
  if (run.status !== 0 || !results.length)
    throw Error((run.stderr + run.stdout).trim() || 'Lean did not elaborate the selected term');
  if (new Set(results).size > 1)
    throw Error('Lean reported multiple distinct types. Check for other typeAt% probes in the file.');
  const normalized = JSON.parse(results[0].slice(8));
  if (typeof normalized !== 'string')
    throw Error('Expected a normalized type string. Rebuild with lake build Syntax.Term.ModTypeAt');
  return { normalized };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    const [file, expression, flag, n, ...extra] = process.argv.slice(2);
    if (!expression || extra.length || (flag != null && (flag !== '--occurrence' || !/^[1-9]\d*$/.test(n))))
      throw Error("Usage: node scripts/typeAt.js FILE.lean 'EXPRESSION' [--occurrence N]");
    const result = typeAt(file, expression, n && Number(n));
    console.log('Normalized:', result.normalized);
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
