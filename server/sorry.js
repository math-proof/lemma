import { execFile } from 'node:child_process';
import { readFileSync, statSync } from 'node:fs';
import { homedir } from 'node:os';
import { REPO_ROOT, moduleToLeanPath, isValidModuleName } from './lean/modulePath.js';

function dependency(module) {
  const probe = `import Lemma.${module}
open Lean
run_meta do
  let env ← getEnv
  let mut todo := ["${module}".toName]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if !m.toString.startsWith "Lemma." then continue
    let some c := env.find? n | continue
    let deps := c.getUsedConstantsAsSet
    if deps.contains \`sorryAx then
      IO.println s!"TARGET {m}"
      return
    todo := deps.toList ++ todo`;
  return new Promise(resolve => {
    const child = execFile('lake', ['env', 'lean', '-j', '2', '--stdin'], {
      cwd: REPO_ROOT, timeout: 20000,
      env: {
        ...process.env,
        LEAN_NUM_THREADS: '2',
        PATH: process.env.PATH + ':' + homedir() + '/.elan/bin',
      },
    }, (err, stdout) => resolve(err ? null : /^TARGET Lemma\.(.+)$/m.exec(stdout)?.[1]));
    child.stdin.on('error', () => resolve(null));
    child.stdin.end(probe);
  });
}

function currentFile(module) {
  if (!isValidModuleName(module) || module.includes('..')) return null;
  const file = moduleToLeanPath(module);
  const artifact = REPO_ROOT + '/.lake/build/lib/lean/Lemma/' + module.replaceAll('.', '/') + '.olean';
  const source = statSync(file, { bigint: true });
  const built = statSync(artifact, { bigint: true });
  if (source.mtimeNs > built.mtimeNs) return null;
  return { file, version: `${source.ctimeNs}:${built.ctimeNs}` };
}

// Only link an unambiguous standalone tactic in a rendered proof.
async function locate(module, loadProof) {
  const target = currentFile(module);
  if (!target) return null;
  const { file } = target;
  const source = readFileSync(file, 'utf8');
  const lines = source.replace(/\/-[\s\S]*?-\/|--[^\n]*|"(?:\\.|[^"\\])*"/g,
    text => text.replace(/[^\n]/g, ' ')).split('\n');
  const tactic = /^\s*sorry\s*$/;
  const hits = lines.flatMap((line, i) => tactic.test(line) ? [i + 1] : []);
  if (hits.length !== 1) return null;
  const { lemma } = await loadProof(module, file);
  const steps = lemma.flatMap(({ proof }, i) => (proof?.by ?? []).flatMap(({ lean }, j) =>
    lean.split('\n').some(line => tactic.test(line)) ? [i + ':proof:' + j] : []));
  if (steps.length !== 1 || currentFile(module)?.version !== target.version) return null;
  return { module, line: hits[0], href: '?lemma=' + encodeURIComponent(module) + '#' + steps[0] };
}

const pending = new Map();
export async function resolveSorry(module, loadProof) {
  try {
    const caller = currentFile(module);
    if (!caller) return null;
    // A rebuild during a probe must not serve the previous declaration's link.
    const key = module + ':' + caller.version;
    if (!pending.has(key)) {
      if (pending.size >= 2) return null;
      pending.set(key, dependency(module).then(target => locate(target, loadProof))
        .finally(() => pending.delete(key)));
    }
    const result = await pending.get(key);
    return currentFile(module)?.version === caller.version ? result : null;
  } catch {
    return null;
  }
}
