import {execFile} from 'node:child_process';
import {realpath, stat, readFile} from 'node:fs/promises';
import {moduleHeader} from '../scripts/prune_import.js';
import path from 'node:path';
import {promisify} from 'node:util';
import {REPO_ROOT} from './lean/modulePath.js';

const run = promisify(execFile);
let busy = false;

export function parseTypeOutput(stdout) {
  const match = /^Normalized: (.+)\n$/s.exec(stdout);
  return match ? {normalized: match[1]} : null;
}

export async function inspectType(req, res) {
  const fail = (code, error) => res.status(code).json({error});
  if (!req.is('application/json') || (req.headers.origin && req.headers.origin !== req.protocol + '://' + req.headers.host))
    return fail(403, 'Use the local IDE.');
  const {path: file, expression, occurrence, line, column = 1} = req.body ?? {};
  if (line != null && (![line,column].every(n => Number.isSafeInteger(n) && n > 0)))
    return fail(400, 'Expected positive line and column numbers.');
  if (typeof file !== 'string' || !file.endsWith('.lean') || file.length > 1024 ||
      file.split(/[\\/]/).some(part => part.startsWith('.')) || file.includes('\0'))
    return fail(400, 'Expected a workspace Lean path.');
  if (typeof expression !== 'string' || !expression.trim() || expression.length > 4096 || expression.includes('\0'))
    return fail(400, 'Expected a nonempty expression up to 4096 characters.');
  if (occurrence !== undefined && (!Number.isSafeInteger(occurrence) || occurrence < 1))
    return fail(400, 'Occurrence must be a positive integer.');
  if (busy) return fail(429, 'Another Lean inspection is running.');
  busy = true;
  try {
    const absolute = path.resolve(REPO_ROOT, file);
    const relative = path.relative(REPO_ROOT, absolute);
    if (relative.startsWith('..') || /^(tmp|node_modules|assets|dist)\//.test(relative) ||
        absolute.endsWith('.echo.lean') || await realpath(absolute) !== absolute)
      return fail(400, 'Expected a workspace Lean source.');
    const info = await stat(absolute);
    if (!info.isFile() || info.size > 2 * 1024 * 1024) return fail(400, 'Invalid or oversized source.');
    const source = await readFile(absolute, 'utf8');
    const {insertAt} = moduleHeader(source);
    let cursor = 0;
    if (line != null) {
      for (let i = 1; i < line; i++) {
        cursor = source.indexOf('\n', cursor) + 1;
        if (!cursor) return fail(400, 'Line outside source.');
      }
      cursor += column - 1;
    }
    let term = expression.trim();
    for (let attempt = 0; ; attempt++) {
      try {
        const args = ['-k', '5s', '90s', process.execPath, 'scripts/typeAt.js', absolute, term];
        let selected = occurrence;
        if (!selected && line != null && term) {
          let count = 0, best = Infinity;
          for (let i = insertAt; (i = source.indexOf(term, i)) !== -1; i += term.length) {
            count++;
            const distance = Math.max(i - cursor, cursor - i - term.length, 0);
            if (distance < best) {
              best = distance;
              selected = count;
            }
          }
        }
        if (selected) args.push('--occurrence', String(selected));
        const {stdout} = await run('/usr/bin/timeout', args, {cwd: REPO_ROOT, maxBuffer: 256 * 1024});
        const result = parseTypeOutput(stdout);
        if (!result) return fail(502, 'Unexpected Lean output.');
        return res.json(result);
      } catch (e) {
        if ([124,137].includes(e.code)) return fail(504, 'Lean inspection timed out.');
        const message = e.stderr?.trim() || 'Lean inspection failed.';
        if (!attempt && message === 'Expression not found after the imports' && term.startsWith('(') && term.endsWith(')')) {
          let depth = 0;
          let i = 0;
          for (; i < term.length; i++) {
            if (term[i] === '(') depth++;
            if (term[i] === ')' && --depth === 0) break;
          }
          if (i === term.length - 1) {
            term = term.slice(1,-1).trim();
            continue;
          }
        }
        return fail(422, message.slice(0, 2048));
      }
    }
  } catch {
    return fail(404, 'Lean source unavailable.');
  } finally {
    busy = false;
  }
}
