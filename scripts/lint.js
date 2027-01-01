#!/usr/bin/env node
/**
 * lint.js relies on [the Lean parser](../server/parser/lean.js) to interpret
 * Lean source and preserve source locations. Detected parser failures stop
 * linting. Report them to @parser with the source and error message.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { resolveLeanFile, promptLeanInput } from './lean/cliInput.js';
import { REPO_ROOT, fileExists } from '../server/lean/modulePath.js';
import { applyLintFixes, lintLeanFile } from './lint/index.js';

const usage = 'usage: node scripts/lint.js [--fix | --no-compile] <lean-file-or-module>';
// `--fix` restyles only: a parenthesis is dropped only when that provably cannot change the parse
// (no token gluing, same re-parse of the enclosing declaration); other fixable warnings are reported
// and left in place.

async function main() {
  const args = process.argv.slice(2).filter((a) => a !== '--');
  if (args.includes('-h') || args.includes('--help')) {
    console.error(usage);
    process.exit(0);
  }
  const fix = args.includes('--fix');
  const compile = !args.includes('--no-compile');

  const leanInput = args.find((a) => !a.startsWith('-')) || (await promptLeanInput());
  if (!leanInput) {
    console.error(usage);
    process.exit(2);
  }

  // `--fix`: apply the lint rules' auto-fixes in place and stop (no compile, no MySQL write)
  if (fix) {
    const { abs, module } = resolveLeanFile(leanInput);
    if (!fileExists(abs)) throw new Error(`file not found: ${abs}`);
    const source = fs.readFileSync(abs, 'utf8');
    const { source: fixed, applied, stable, skipped } = applyLintFixes(source, { file: module });
    console.log(abs);
    if (fixed === source) {
      console.log(skipped.length
        ? `no fixes (${skipped.length} rewrite(s) skipped: not provably parse-preserving)`
        : 'no fixes');
      return;
    }
    fs.writeFileSync(abs, fixed);
    const rules = [...new Set(applied.map((a) => a.rule))].join(', ');
    console.log(`fixed ${applied.length} occurrence(s): ${rules}`);
    if (skipped.length) {
      const skippedRules = [...new Set(skipped.map((a) => a.rule))].join(', ');
      console.log(`skipped ${skipped.length} rewrite(s) that cannot be proved parse-preserving: ${skippedRules}`);
      console.log(`  run \`node scripts/lint.js ${leanInput}\` to see them as warnings`);
    }
    if (!stable) console.log('note: reached the fix round limit; re-run to check for further fixes');
    return;
  }

  const { abs, module } = resolveLeanFile(leanInput);
  if (!fileExists(abs)) throw new Error('file not found: ' + abs);
  if (compile) {
    const { get_lake_path, get_lean_env, spawnLakeLean } = await import('../server/lean/echo2vue.js');
    const compilation = await spawnLakeLean(get_lake_path(), ['env', 'lean', '-j', '2', abs], {
      cwd: REPO_ROOT,
      env: { ...get_lean_env(REPO_ROOT), LEAN_NUM_THREADS: '2' },
    });
    if (compilation.error) throw compilation.error;
    console.log(abs);
    if (compilation.stdout) process.stdout.write(compilation.stdout);
    if (compilation.stderr) process.stderr.write(compilation.stderr);
    if (compilation.status !== 0) {
      process.exitCode = compilation.status || 1;
      return;
    }
  } else {
    console.log(abs);
  }
  const source = fs.readFileSync(abs, 'utf8');
  const code = { warning: await lintLeanFile(source, abs, { file: path.relative(REPO_ROOT, abs), root: REPO_ROOT }) };
  // lint warnings (`code.warning`: AGENTS.md style rules, scripts/lint/): printed only — not Lean errors, not saved,
  // no effect on the exit status
  const warnings = Array.isArray(code?.warning) ? code.warning : [];
  for (const w of warnings) {
    const loc = w.line != null ? `:${w.line}${w.col != null ? `:${w.col}` : ''}` : '';
    console.warn(`warning${loc}: ${w.info}`);
    // AST rules quote the offending statement; `w.line` is the node's 1-based source line
    if (w.stmt) console.warn(w.stmt.split('\n').map((l) => `    > ${l}`).join('\n'));
  }
  if (warnings.length) {
    console.warn(`${warnings.length} style warning(s): fix them and re-run \`node scripts/lint.js ${compile ? '' : '--no-compile '}${leanInput}\` until none remain`);
  }

  console.log(compile ? `OK: compiled ${module}` : `Style checked ${module}`);
}

if (process.argv[1] && path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url))) {
  main().catch((e) => {
    console.error(e.message || e);
    process.exit(1);
  });
}

