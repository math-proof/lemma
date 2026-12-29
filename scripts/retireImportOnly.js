/** Preview a redundant Lean bridge. --build applies the expansion and checks
 * each direct importer sequentially, rolling back the edit on failure.
 * --allow-existing-errors applies with strict source and baseline caller checks.
 * --no-build applies the same checked edits without invoking Lake.
 * node scripts/retireImportOnly.js [--dry-run|--build|--no-build|--allow-existing-errors|--batch-baseline] (Class|Abbrev|Structure|Syntax)/path/File.lean
 */
import { baselineCheck, batchBaselineCheck, applyMoveEdits } from './moveVerification.js';
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';
import { REPO_ROOT } from '../server/lean/modulePath.js';
import { get_lake_path, get_lean_env } from '../server/lean/echo2vue.js';
import { expandImportOnlyModule, isImportOnly } from './defMove.js';
import { importEntries } from './prune_import.js';

export function planImportOnly(module, source) {
  if (!importEntries(source).length || !isImportOnly(source))
    throw Error('Not import-only. Relocate all declarations and attributes first.');
  return expandImportOnlyModule(module, source);
}

export function retireImportOnly(file, { build = false, noBuild = false, allowExistingErrors = false, batchBaseline = false } = {}) {
  if (allowExistingErrors || batchBaseline) build = true;
  if (build && noBuild) throw Error('Choose either --build or --no-build');
  const abs = fs.realpathSync(file);
  const rel = path.relative(REPO_ROOT, abs).split(path.sep).join('/');
  if (!/^(?:Class|Abbrev|Structure|Syntax)\/[^.]+\.lean$/u.test(rel) || abs !== path.resolve(file))
    throw Error('Expected a Class/, Abbrev/, Structure/ or Syntax/ Lean source inside the repository');
  const source = fs.readFileSync(abs, 'utf8');
  const module = rel.slice(0, -5).replaceAll('/', '.');
  const edits = planImportOnly(module, source);
  if (!edits || edits.some(e => e.abs === abs)) throw Error('Cannot safely expand all importers');
  const callers = edits.map(e => e.file);
  if (!build && !noBuild) return callers;
  const check = batchBaseline ? batchBaselineCheck(module, edits) : allowExistingErrors ? baselineCheck(module, edits) : null;
  const verify = target => {
    const result = spawnSync(get_lake_path(), ['build', target], {
      cwd: REPO_ROOT, stdio: 'inherit', env: { ...get_lean_env(REPO_ROOT), LEAN_NUM_THREADS: '2' },
    });
    if (result.status !== 0) throw result.error ?? Error('Build failed for ' + target);
  };
  if (build && !check) verify(module);
  applyMoveEdits([...edits, { abs, original: source, updated: null }], () => {
    if (check) check([]);
    else if (build) for (const caller of edits) verify(caller.module);
  });
  return callers;
}

if (process.argv[1] && pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url) {
  try {
    const args = process.argv.slice(2);
    const files = args.filter(s => !s.startsWith('--'));
    const batchBaseline = args.includes('--batch-baseline');
    if (files.length !== 1 || args.length > 2 || args.some(s => s.startsWith('--') && !['--build', '--dry-run', '--no-build', '--allow-existing-errors', '--batch-baseline'].includes(s)))
      throw Error('Usage: node scripts/retireImportOnly.js [--dry-run|--build|--no-build|--allow-existing-errors|--batch-baseline] (Class|Abbrev|Structure|Syntax)/path/File.lean');
    const allowExistingErrors = args.includes('--allow-existing-errors');
    const build = batchBaseline || allowExistingErrors || args.includes('--build');
    const noBuild = args.includes('--no-build');
    const callers = retireImportOnly(files[0], { build, noBuild, allowExistingErrors, batchBaseline });
    const status = noBuild ? '[no-build] Retired' : build ? 'Retired' : '[dry-run] Would retire';
    console.log(status, files[0], 'with', callers.length, 'direct importers');
    for (const file of callers) console.log(file);
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
