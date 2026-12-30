/** Preview a redundant Lean bridge. --build applies the expansion and checks
 * each direct importer sequentially, rolling back the edit on failure.
 * --allow-existing-errors applies with strict source and baseline caller checks.
 * --no-build applies the same checked edits without invoking Lake.
 * Abbrev P2M re-exports require --build, exact duplicate commands in a
 * direct public Def import and compiled alias coverage. Preview checks text only.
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
import { blankLeanComments } from './lint/scan.js';

// P2M export text alone is insufficient: aliases depend on the current
// namespace and on which declarations exist when the command runs.
export function p2mProvider(source, read = file => fs.readFileSync(file, 'utf8')) {
  const imports = importEntries(source);
  if (!imports.some(e => e.module === 'Theorem.Int.P2MUtil' && e.prefix === 'public import'))
    throw Error('Missing public P2MUtil import');
  const lines = source.split(/\r?\n/);
  const exports = new Set();
  const code = blankLeanComments(source, []).split(/\r?\n/);
  for (const [i, raw] of lines.entries()) {
    const line = raw.trim();
    if (!code[i].trim() && !line.includes('"')) continue;
    if (/^p2m_export "[^"\\]+" "[^"\\]+"$/.test(line) && code[i].trim() === 'p2m_export') {
      exports.add(line);
      continue;
    }
    if (/^p2m_(open|open_scoped|reactivate) "[^"\\]+"$/.test(line) && code[i].trim() === line.split(' ')[0]) continue;
    if (!line.includes('"') && /^(module|public section|section|end|(?:namespace|end|open|public import) [\p{L}_][\p{L}\p{N}_'.]*|set_option (?:autoImplicit false|(?:synthInstance\.)?maxHeartbeats \d+))$/u.test(code[i].trim())) continue;
    throw Error('Not import-only. Unexpected P2M module command at line ' + (i + 1));
  }
  if (!exports.size) throw Error('No P2M exports to verify');
  for (const entry of imports) {
    if (entry.prefix !== 'public import' || !/^Def\.\w+(?:\.\w+)*$/.test(entry.module)) continue;
    const file = path.join(REPO_ROOT, entry.module.replaceAll('.', '/') + '.lean');
    const text = read(file);
    const masked = blankLeanComments(text, []).split(/\r?\n/);
    const provided = new Set(text.split(/\r?\n/).filter((_, i) => masked[i].trim() === 'p2m_export').map(s => s.trim()));
    if ([...exports].every(s => provided.has(s))) return { name: entry.module, file, text };
  }
  throw Error('No direct public Def import repeats every P2M export');
}

function verifyAliases(module, provider) {
  const input = `import Lean
import ${module}
open Lean in
run_cmd do
  let env ← getEnv
  let some src := env.getModuleIdx? "${module}".toName | throwError "missing source"
  let some dep := env.getModuleIdx? "${provider.name}".toName | throwError "missing provider"
  let aliases := aliasExtension.getModuleEntries env src
  let imported := aliasExtension.getModuleEntries env dep
  if aliases.isEmpty || !aliases.all (fun pair => imported.contains pair) then
    throwError "P2M exports are not covered by the public import"
  IO.println s!"P2M_ALIASES_OK {aliases.size}"
`;
  const result = spawnSync(get_lake_path(), ['env', 'lean', '-j', '2', '--stdin'], {
    cwd: REPO_ROOT, input, encoding: 'utf8', env: { ...get_lean_env(REPO_ROOT), LEAN_NUM_THREADS: '2' },
  });
  if (result.status !== 0 || !/^P2M_ALIASES_OK \d+$/m.test(result.stdout))
    throw result.error ?? Error('P2M alias verification failed\n' + result.stdout + result.stderr);
}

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
  const p2m = /^Abbrev(?:\.\w+)+$/.test(module) && /^\s*p2m_export\b/m.test(blankLeanComments(source, []));
  if (p2m && (noBuild || allowExistingErrors || batchBaseline))
    throw Error('P2M retirement requires strict --build verification');
  const provider = p2m && p2mProvider(source);
  const edits = provider ? expandImportOnlyModule(module, source) : planImportOnly(module, source);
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
  function checkProvider() {
    if (provider && fs.readFileSync(provider.file, 'utf8') !== provider.text)
      throw Error('Concurrent edit to ' + provider.file);
  }
  if (provider) {
    verifyAliases(module, provider);
    checkProvider();
  }
  applyMoveEdits([...edits, { abs, original: source, updated: null }], () => {
    if (check) check([]);
    else if (build) for (const caller of edits) verify(caller.module);
    checkProvider();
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
