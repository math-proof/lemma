import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { stripVTControlCharacters } from 'node:util';
import { REPO_ROOT } from '../server/lean/modulePath.js';
import { get_lake_path, get_lean_env } from '../server/lean/echo2vue.js';

function lakeBuild(module) {
  const result = spawnSync(get_lake_path(), ['build', ...[module].flat()], {
    cwd: REPO_ROOT, encoding: 'utf8', maxBuffer: 200 * 1024 * 1024,
    env: { ...get_lean_env(REPO_ROOT), LEAN_NUM_THREADS: '2' },
  });
  if (result.error || result.signal || ![0, 1].includes(result.status))
    throw result.error ?? Error('Lake interrupted for ' + module + ': ' + (result.signal ?? result.status));
  return { status: result.status, output: result.stdout + '\n' + result.stderr };
}

// Expansion only changes the import block. Map diagnostics in the unchanged
// suffix back to their exact original lines, retaining columns and messages.
function originalLocation(message, edit) {
  if (edit instanceof Map) edit = edit.get(message.match(/^(?:error|warning): (.+?\.lean):/)?.[1]);
  if (!edit || edit.original === edit.updated) return message;
  const before = edit.original.split('\n'), after = edit.updated.split('\n');
  let i = after.length, j = before.length;
  while (i && j && after[i - 1] === before[j - 1]) { i--; j--; }
  return message.replace(/^((?:error|warning): (.+?\.lean):)(\d+):/, (all, prefix, file, line) =>
    (file === edit.file || file === edit.abs) && Number(line) > i ? prefix + (Number(line) - i + j) + ':' : all);
}

function diagnostics(module, result, edit) {
  const lines = stripVTControlCharacters(result.output).replaceAll('\r', '').split('\n');
  const entries = [];
  let block = [], summary = false;
  function flush() {
    if (block.length) entries.push(originalLocation(block.join('\n').trimEnd(), edit));
    block = [];
  }
  for (const line of lines) {
    if (/^(?:error:|warning:|info:|trace:|[✖✔⚠ℹ]|Some required targets logged failures:|Build completed)/u.test(line)) flush();
    if (line === 'Some required targets logged failures:') summary = true;
    else if (summary && line.startsWith('- ')) entries.push('target: ' + line.slice(2));
    else if (line.startsWith('✖')) entries.push('target: ' + line
      .replace(/^✖\s*(?:\[\d+\/\d+\]\s*)?(?:Building|Replaying|Running)\s+/, '')
      .replace(/ \(\d+(?:\.\d+)?(?:ms|s|m|h)\)$/, ''));
    else if (/^(error|warning):/.test(line) && line !== 'error: build failed') block.push(line);
    else if (block.length) block.push(line);
  }
  flush();
  if (result.status && !entries.some(s => /^error: .+\.lean:\d+:\d+:/.test(s)))
    throw Error('Cannot verify Lake failure for ' + module + '\n' + result.output);
  return entries;
}

// Capture each caller separately: a failing dependency in one build must
// never excuse the same diagnostic in another caller that used to pass.
export function baselineCheck(source, callers, build = lakeBuild, log = console.error, batch = false) {
  function requireSuccess(module) {
    const result = build(module);
    if (result.status) throw Error('Required build failed for ' + module + '\n' + result.output);
  }
  requireSuccess(source);
  if (batch && callers.length) {
    const modules = [...new Set(callers.map(c => c.module))];
    const locations = new Map();
    for (const c of callers) {
      locations.set(c.file, c);
      if (c.abs) locations.set(c.abs, c);
    }
    // Keep every failed target and source location in the comparison. A
    // shared failing dependency alone cannot excuse another failed target.
    callers = [{ module: modules, locations }];
  }
  const baseline = callers.map(edit => {
    const result = build(edit.module);
    const entries = diagnostics(edit.module, result);
    if (result.status) log('[baseline] ' + edit.module + '\n' + entries.join('\n'));
    return { edit, entries, status: result.status };
  });
  return required => {
    for (const module of required) requireSuccess(module);
    const failures = [];
    for (const { edit, entries, status } of baseline) {
      const result = build(edit.module);
      const counts = new Map();
      for (const item of entries) counts.set(item, (counts.get(item) ?? 0) + 1);
      const added = diagnostics(edit.module, result, edit.locations ?? edit).filter(item => {
        const n = counts.get(item) ?? 0;
        if (!n) return true;
        counts.set(item, n - 1);
        return false;
      });
      // Replayed import warnings can move when the import block expands.
      // Keep them visible without treating a warning as a build failure.
      const regressions = added.filter(item => {
        if (!item.startsWith('warning:')) return true;
        log(item);
        return false;
      });
      if (regressions.length || (!status && result.status))
        failures.push('[regression] ' + edit.module + '\n' + regressions.join('\n'));
      else if (result.status) log('[unchanged baseline failure] ' + edit.module);
    }
    if (failures.length) throw Error(failures.join('\n'));
  };
}

export function batchBaselineCheck(source, callers, build, log) {
  return baselineCheck(source, callers, build, log, true);
}

export function applyMoveEdits(edits, verify) {
  const applied = [];
  try {
    for (const edit of edits) {
      const { abs, original, updated } = edit;
      if (original === null) {
        fs.mkdirSync(path.dirname(abs), { recursive: true });
        fs.writeFileSync(abs, updated, { flag: 'wx' });
      } else {
        if (fs.readFileSync(abs, 'utf8') !== original) throw Error('Concurrent edit to ' + abs);
        if (updated === null) fs.unlinkSync(abs);
        else fs.writeFileSync(abs, updated);
      }
      applied.push(edit);
    }
    verify();
  } catch (error) {
    for (const { abs, original, updated } of applied.reverse()) {
      try {
        if (updated === null) fs.writeFileSync(abs, original, { flag: 'wx' });
        else if (fs.readFileSync(abs, 'utf8') !== updated) throw Error('concurrent change');
        else if (original === null) fs.unlinkSync(abs);
        else fs.writeFileSync(abs, original);
      } catch (conflict) {
        console.error('Could not roll back ' + abs + ': ' + conflict.message);
      }
    }
    throw error;
  }
}
