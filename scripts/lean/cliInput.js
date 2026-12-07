import path from 'node:path';
import readline from 'node:readline/promises';
import { stdin as input, stdout as output } from 'node:process';
import { REPO_ROOT, leanPathToModule, moduleToLeanPath, fileExists } from '../../server/lean/modulePath.js';

export function resolveLeanFile(input) {
  const raw = String(input ?? '').trim();
  if (!raw) throw new Error('missing lean file or module');
  if (raw.endsWith('.echo.lean')) throw new Error(`skip echo sidecar: ${raw}`);

  if (raw.endsWith('.lean') || raw.includes('/') || raw.includes('\\')) {
    const abs = path.isAbsolute(raw)
      ? path.normalize(raw)
      : path.normalize(path.join(process.cwd(), raw));
    const fromRoot = path.normalize(path.join(REPO_ROOT, raw));
    const chosen = fileExists(abs) ? abs : fileExists(fromRoot) ? fromRoot : abs;
    const rel = path.relative(REPO_ROOT, chosen);
    if (rel.startsWith('Theorem' + path.sep) && chosen.endsWith('.lean')) {
      return { abs: chosen, module: rel.slice(0, -5).split(path.sep).join('.'), theorem: true };
    }
    const module = leanPathToModule(chosen, REPO_ROOT);
    if (!module) throw new Error(`not under Lemma/ or Theorem/: ${chosen}`);
    return { abs: chosen, module };
  }

  if (raw.startsWith('Theorem.')) {
    const parts = raw.split('.');
    if (parts.some((part) => !part)) throw new Error(`bad module: ${raw}`);
    const abs = path.join(REPO_ROOT, ...parts) + '.lean';
    return { abs, module: raw, theorem: true };
  }
  const abs = moduleToLeanPath(raw);
  if (!abs) throw new Error(`bad module: ${raw}`);
  return { abs, module: raw };
}

export async function promptLeanInput() {
  const rl = readline.createInterface({ input, output });
  try {
    return (await rl.question('Lean file path: ')).trim();
  } finally {
    rl.close();
  }
}


