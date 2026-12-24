/**
 * Node port of `request/rename` (POST `old`, `new` as dotted modules under `Lemma/`).
 * Runs the Node rename CLI, including its MySQL hierarchy updates.
 * Folder rename via `package` is not implemented (use dotted `old` and `new`).
 */
import path from 'path';
import { spawnSync } from 'node:child_process';
import { REPO_ROOT, moduleToLeanPath, fileExists } from './modulePath.js';
import { getMysqlPool } from './fetchLemmaMysql.js';

/** @param {string} m */
function isSafeLemmaModule(m) {
  if (!m || typeof m !== 'string') return false;
  if (m.includes('..') || m.includes('/') || m.includes('\\') || m.includes('#')) return false;
  const parts = m.split('.').filter(Boolean);
  if (parts.length === 0) return false;
  return parts.every((p) => /^[A-Za-z][A-Za-z0-9_'!?₀-₉]*$/.test(p));
}

async function updateMysqlFallback(oldModule, newModule) {
  const pool = getMysqlPool();
  if (!pool) return;
  const oldImport = `Lemma.${oldModule}`;
  const newImport = `Lemma.${newModule}`;
  try {
    await pool.query('UPDATE lemma SET module = ? WHERE module = ?', [newModule, oldModule]);
    await pool.query(
      `UPDATE lemma SET imports = JSON_REPLACE(
        imports, JSON_UNQUOTE(JSON_SEARCH(imports, 'one', ?)), ?
      ) WHERE JSON_CONTAINS(imports, JSON_QUOTE(?))`,
      [oldImport, newImport, oldImport]
    );
  } catch (error) {
    console.warn('[rename mysql]', error.message);
  }
}

/**
 * @param {string} old
 * @param {string} new_
 */
function runRenameCli(old, new_) {
  const cwd = REPO_ROOT;
  return spawnSync(process.execPath, ['scripts/lemmaMove.js', old, new_], {
    cwd,
    env: { ...process.env, LEAN_LIB: 'Lemma', LEAN_NUM_THREADS: '2' },
    encoding: 'utf-8',
    maxBuffer: 50 * 1024 * 1024,
    windowsHide: true,
  });
}

/**
 * @param {import('express').Request} req
 * @param {import('express').Response} res
 */
export async function handleRenameLemma(req, res) {
  const body = req.body && typeof req.body === 'object' ? req.body : {};
  const pkg = body.package != null && String(body.package).trim() !== '' ? String(body.package) : null;

  if (pkg != null) {
    res.status(501).json({
      error:
        'Package-scoped rename (POST package + old/new) is not implemented. Use dotted `old` and `new`.'
    });
    return;
  }

  const old = String(body.old ?? '')
    .trim()
    .replace(/\//g, '.');
  const new_ = String(body.new ?? '')
    .trim()
    .replace(/\//g, '.');

  if (!old || !new_) {
    res.status(400).json({ error: 'missing old or new' });
    return;
  }
  if (old === new_) {
    res.status(200).json('renamed!');
    return;
  }
  if (!isSafeLemmaModule(old) || !isSafeLemmaModule(new_)) {
    res.status(400).json({ error: 'invalid module' });
    return;
  }

  const oldAbs = moduleToLeanPath(old);
  const newAbs = moduleToLeanPath(new_);
  if (!oldAbs || !newAbs) {
    res.status(400).json({ error: 'invalid module path' });
    return;
  }

  const lemmaRoot = path.join(REPO_ROOT, 'Lemma');
  const relOld = path.relative(path.resolve(lemmaRoot), path.resolve(oldAbs));
  const relNew = path.relative(path.resolve(lemmaRoot), path.resolve(newAbs));
  if (!relOld || relOld.startsWith('..') || path.isAbsolute(relOld)) {
    res.status(400).json({ error: 'old path outside Lemma/' });
    return;
  }
  if (!relNew || relNew.startsWith('..') || path.isAbsolute(relNew)) {
    res.status(400).json({ error: 'new path outside Lemma/' });
    return;
  }

  if (fileExists(newAbs)) {
    res.status(409).type('text/plain; charset=utf-8').send(`${newAbs} already exists`);
    return;
  }
  if (!fileExists(oldAbs)) {
    res.status(404).type('text/plain; charset=utf-8').send(`source ${oldAbs} does not exist`);
    return;
  }

  const result = runRenameCli(old, new_);
  if (result.status !== 0) {
    const errOut = [result.error?.message, result.stderr, result.stdout].filter(Boolean).join('\n').trim();
    console.error('[rename]', errOut || `exit ${result.status}`);
    res.status(500).type('text/plain; charset=utf-8').send(errOut || `rename CLI exited with code ${result.status}`);
    return;
  }

  if (!/\.[a-z_]+$/.test(new_) && /^(?:warning: mysql client not found|warning: could not connect to MySQL|warning: MySQL hierarchy update failed:)/m.test(result.stderr)) {
    await updateMysqlFallback(old, new_);
  }

  /** JSON string `"renamed!"` for the client. */
  res.status(200).json('renamed!');
}
