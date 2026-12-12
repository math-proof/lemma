/**
 * Locate a Lean declaration by its fully qualified name.
 *
 * `rg` scans `*.lean` sources (the project, `.lake/packages`, and Lean core, not
 * `.lake/build` or `*.echo.lean`). A direct `def Matrix.band_part` matches
 * immediately. A Mathlib declaration written inside `namespace Matrix` as
 * `theorem of_apply` matches on a second pass: the declaration keyword plus
 * the last name segment, then the open `namespace` stack at that line must
 * equal the qualifier (`Matrix`).
 */
import { spawn } from 'node:child_process';
import { existsSync } from 'node:fs';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { REPO_ROOT } from './modulePath.js';
import { findRipgrep } from '../vscode.js';
import { resolveLocalFieldDefinition } from './localFieldDefinition.js';

const DECL = 'def|theorem|lemma|abbrev|axiom|instance|class|structure|inductive|opaque';
const NAME_RE = /^[\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}_][\p{L}\p{N}_'!?]*)*$/u;

function declarationPattern(name) {
  return `(?:^|\\s)(?:${DECL})\\s+${escapeRegExp(name)}(?:[^\\p{L}\\p{N}_'.!?]|$)`;
}

async function searchRoots() {
  // Pass gitignored dependencies explicitly so ripgrep searches them.
  const roots = ['.'];
  if (existsSync(path.join(REPO_ROOT, '.lake', 'packages'))) roots.push('.lake/packages');

  // Resolve the project's installed Elan toolchain without invoking Elan,
  // which could attempt an installation when the toolchain is absent.
  const toolchain = (await fs.readFile(path.join(REPO_ROOT, 'lean-toolchain'), 'utf8').catch(() => '')).trim();
  const installedName = toolchain.replaceAll('/', '--').replaceAll(':', '---');
  if (/^[a-z\d][a-z\d._+-]*$/i.test(installedName)) {
    const sources = path.join(os.homedir(), '.elan', 'toolchains', installedName, 'src', 'lean');
    if (existsSync(sources)) roots.push(sources);
  }
  return roots;
}

function escapeRegExp(text) {
  return text.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

function parseHits(stdout) {
  const hits = [];
  for (const line of String(stdout).split('\n')) {
    if (!line) continue;
    const match = /^(.+?):(\d+):(.*)$/.exec(line);
    if (!match) continue;
    const file = match[1].replaceAll('\\', '/').replace(/^\.\//, '');
    hits.push({ path: file, line: Number(match[2]), text: match[3] });
  }
  return hits;
}

function runRg(pattern, roots) {
  return new Promise((resolve) => {
    const child = spawn(findRipgrep(), [
      '-n', '--no-heading', '--color', 'never',
      '-g', '*.lean',
      '-g', '!*.echo.lean',
      '-g', '!.lake/build/**',
      '-g', '!node_modules/**',
      '-g', '!.git/**',
      '-e', pattern,
      ...roots,
    ], { cwd: REPO_ROOT });
    let out = '';
    let err = '';
    const timer = setTimeout(() => { child.kill('SIGKILL'); }, 8000);
    child.stdout.on('data', (chunk) => {
      if (out.length < 4_000_000) out += chunk;
    });
    child.stderr.on('data', (chunk) => { err += chunk; });
    child.on('error', (error) => {
      clearTimeout(timer);
      resolve({ ok: false, error: error.message, hits: [] });
    });
    child.on('close', () => {
      clearTimeout(timer);
      resolve({ ok: true, hits: parseHits(out), error: err });
    });
  });
}

/** Namespace segments open at the start of 1-based `lineNo`. Sections do not contribute. */
export function namespacePrefix(source, lineNo) {
  const lines = String(source).split('\n');
  const stack = [];
  const limit = Math.min(Math.max(lineNo - 1, 0), lines.length);
  for (let i = 0; i < limit; i++) {
    const code = lines[i].replace(/--.*$/, '').trim();
    let match = /^namespace\s+([A-Za-z0-9_'.]+)/.exec(code);
    if (match) {
      for (const seg of match[1].split('.')) {
        if (seg) stack.push({ kind: 'namespace', name: seg });
      }
      continue;
    }
    if (/^section\b/.test(code)) {
      match = /^section\s+([A-Za-z0-9_'.]+)/.exec(code);
      stack.push({ kind: 'section', name: match ? match[1] : '' });
      continue;
    }
    match = /^end\b(?:\s+([A-Za-z0-9_'.]+))?/.exec(code);
    if (!match) continue;
    if (!match[1]) {
      stack.pop();
      continue;
    }
    for (const seg of match[1].split('.').reverse()) {
      if (!seg) continue;
      while (stack.length && stack[stack.length - 1].name !== seg) stack.pop();
      if (stack.length && stack[stack.length - 1].name === seg) stack.pop();
    }
  }
  return stack.filter((frame) => frame.kind === 'namespace').map((frame) => frame.name).join('.');
}

function columnOf(text, token) {
  const at = text.indexOf(token);
  return at < 0 ? 1 : at + 1;
}

function rank(hit) {
  if (path.isAbsolute(hit.path)) return 2;
  return hit.path.startsWith('.lake/') ? 1 : 0;
}

function byPreference(a, b) {
  return rank(a) - rank(b) || a.path.localeCompare(b.path) || a.line - b.line;
}

function chosen(name, hits) {
  const matches = hits.map((hit) => ({
    path: hit.path,
    line: hit.line,
    column: hit.column,
  }));
  const best = matches[0];
  return {
    ok: true,
    name,
    path: best.path,
    line: best.line,
    column: best.column,
    ...(matches.length > 1 ? { matches } : {}),
  };
}

/** Retry a proven local receiver as `Function.<field>` after a direct miss. */
async function localFieldFallback(name, context) {
  if (!context?.path || context?.line == null || context?.line === '') return null;
  if ((name.match(/\./g) || []).length !== 1) return null;
  let resolved;
  try {
    resolved = await resolveLocalFieldDefinition({ ...context, name });
  } catch {
    return null;
  }
  if (!resolved?.ok || !resolved.resolvedName) return null;

  let result;
  try {
    result = await findLeanDefinition(resolved.resolvedName);
  } catch {
    return null;
  }
  if (!result.ok || !result.path) return null;
  return {
    ...result,
    resolvedName: resolved.resolvedName,
    resolvedFrom: name,
  };
}

/**
 * @param {string} rawName fully qualified declaration name, e.g. `Matrix.band_part`
 * @param {{path?: string, line?: string|number, column?: string|number}} [context]
 * @returns {Promise<{ ok: boolean, name?: string, path?: string, line?: number, column?: number, error?: string, resolvedName?: string, resolvedFrom?: string }>}
 */
export async function findLeanDefinition(rawName, context = {}) {
  const name = String(rawName ?? '').trim();
  if (!NAME_RE.test(name) || name.length > 512) {
    return { ok: false, error: 'invalid name' };
  }
  const roots = await searchRoots();
  const qualified = await runRg(declarationPattern(name), roots);
  if (!qualified.ok) return { ok: false, error: qualified.error || 'rg failed' };
  if (qualified.hits.length) {
    const hits = qualified.hits
      .map((hit) => ({ ...hit, column: columnOf(hit.text, name) }))
      .sort(byPreference);
    return chosen(name, hits);
  }

  const dot = name.lastIndexOf('.');
  if (dot <= 0) return { ok: false, error: `not found: ${name}` };
  const qualifier = name.slice(0, dot);
  const tail = name.slice(dot + 1);
  const nested = await runRg(declarationPattern(tail), roots);
  if (!nested.ok) return { ok: false, error: nested.error || 'rg failed' };

  const hits = [];
  const seen = new Set();
  for (const hit of nested.hits) {
    const key = `${hit.path}:${hit.line}`;
    if (seen.has(key)) continue;
    seen.add(key);
    let source;
    try {
      source = await fs.readFile(path.resolve(REPO_ROOT, hit.path), 'utf8');
    } catch {
      continue;
    }
    if (namespacePrefix(source, hit.line) !== qualifier) continue;
    hits.push({ ...hit, column: columnOf(hit.text, tail) });
    if (hits.length >= 20) break;
  }
  if (!hits.length) {
    return (await localFieldFallback(name, context)) || { ok: false, error: `not found: ${name}` };
  }
  hits.sort(byPreference);
  return chosen(name, hits);
}
