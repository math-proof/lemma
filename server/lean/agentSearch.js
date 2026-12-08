/**
 * One read-only `dsh --profile headless --json` run.
 * `--json` is dsh's stream: newline-delimited events are forwarded as they arrive.
 */
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { REPO_ROOT } from './modulePath.js';

const TIMEOUT_MS = Number(process.env.DSH_SEARCH_TIMEOUT_MS) || 600000;
const MAX_QUERY = 500;

function resolveDsh() {
  if (process.env.DSH_BIN) return process.env.DSH_BIN;
  const beside = path.join(path.dirname(process.execPath), 'dsh');
  if (fs.existsSync(beside)) return beside;
  return 'dsh';
}

/** Launch env wins over the saved GUI credential, which has no balance. */
function childEnv() {
  const env = { ...process.env };
  if (env.DEEPSEEK_API_KEY) return env;
  const home = process.env.DSH_HOME || path.join(process.env.HOME || '', '.dsh');
  let text = '';
  try {
    text = fs.readFileSync(path.join(home, '.env'), 'utf8');
  } catch {
    return env;
  }
  for (const line of text.split('\n')) {
    const match = line.match(/^\s*DEEPSEEK_API_KEY\s*=\s*(.*?)\s*$/);
    if (match && match[1]) env.DEEPSEEK_API_KEY = match[1].replace(/^['"]|['"]$/g, '');
  }
  return env;
}

function publicError(text) {
  const raw = String(text || '');
  const line = raw.split('\n').map((s) => s.trim()).filter((s) => s.startsWith('dsh:')).at(-1);
  return (line || raw)
    .replace(/sk-[A-Za-z0-9_-]+/g, 'sk-…')
    .replace(/\s+/g, ' ')
    .trim()
    .slice(0, 500);
}

function taskFor(query) {
  return [
    'Search this Lean 4 repository for lemmas related to the query.',
    'Use grep and read. Do not edit files, do not run git, and do not change the repository.',
    'Reply in the same language as the query.',
    'List the relevant lemma modules. Put each module path in backticks, then one sentence on why it matches.',
    'Look under Lemma/.',
    'If nothing is related, say that no related lemma was found.',
    '',
    'Query:',
    query,
    '',
  ].join('\n');
}

function writeEvent(res, event) {
  res.write(`${JSON.stringify(event)}\n`);
}

export function handleAgentSearch(req, res) {
  const q = String(req.query.q ?? '').replace(/\0/g, '').trim();
  if (!q) {
    res.status(400).json({ error: 'missing query' });
    return;
  }
  if (q.length > MAX_QUERY) {
    res.status(400).json({ error: 'query is too long' });
    return;
  }
  res.setHeader('Content-Type', 'application/x-ndjson; charset=utf-8');
  res.setHeader('Cache-Control', 'no-cache');
  res.setHeader('X-Accel-Buffering', 'no');
  res.flushHeaders();
  res.socket?.setNoDelay(true);

  const child = spawn(resolveDsh(), [
    '--profile', 'headless',
    '--json',
    '--permission-mode', 'read-only',
    '--approval-policy', 'never',
    '-',
  ], {
    cwd: REPO_ROOT,
    env: childEnv(),
    stdio: ['pipe', 'pipe', 'pipe'],
  });
  let err = '';
  let sawFinal = false;
  let aborted = false;
  const timer = setTimeout(() => {
    writeEvent(res, { type: 'error', message: 'agent search timed out' });
    child.kill('SIGTERM');
    setTimeout(() => child.kill('SIGKILL'), 5000);
  }, TIMEOUT_MS);
  res.on('close', () => {
    if (!res.writableEnded) {
      aborted = true;
      clearTimeout(timer);
      child.kill('SIGTERM');
    }
  });
  child.stdout.on('data', (chunk) => {
    const text = chunk.toString('utf8');
    if (text.includes('"type":"final"')) sawFinal = true;
    if (!res.writableEnded) res.write(text);
  });
  child.stderr.on('data', (chunk) => {
    err = (err + chunk.toString('utf8')).slice(-4000);
  });
  child.on('error', (e) => {
    clearTimeout(timer);
    const missing = e && e.code === 'ENOENT';
    if (!res.writableEnded) {
      writeEvent(res, { type: 'error', message: missing ? 'dsh is not installed' : publicError(e.message) });
      res.end();
    }
  });
  child.on('close', (code) => {
    clearTimeout(timer);
    if (res.writableEnded || aborted) return;
    if (code !== 0 && !sawFinal) {
      console.error('[agent-search]', publicError(err) || `dsh exited ${code}`);
      writeEvent(res, { type: 'error', message: publicError(err) || `dsh exited ${code}` });
    }
    res.end();
  });
  child.stdin.end(taskFor(q));
}