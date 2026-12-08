/**
 * Git status + diff backend for the `/lean/vscode` Vue page (VSCode-like).
 *
 * Everything here shells out to the system `git` in REPO_ROOT — no extra deps:
 *   - `git status --porcelain=v2 --branch`  → structured staged / unstaged / untracked
 *   - `git diff [--cached] -- <path>`        → unified diff text
 *   - `git diff --no-index -- /dev/null <p>` → untracked file shown as all-added
 *
 * The diff is parsed into side-by-side rows (left = old, right = new) so the
 * Vue page can render a two-pane diff without pulling in a diff library.
 */
import { spawn } from 'node:child_process';
import path from 'node:path';
import os from 'node:os';
import { existsSync, readdirSync, realpathSync } from 'node:fs';
import { writeFile as fsWriteFile, mkdir, readdir, readFile, realpath, rm, stat } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { REPO_ROOT } from './lean/modulePath.js';

const require = createRequire(import.meta.url);

// Network git commands (push/fetch/pull/ls-remote) must reach GitHub through
// the Clash proxy: the server often runs without proxy env and a direct
// connection is blocked. Both vars stay overridable from the environment.
const PROXY_URL = process.env.HTTPS_PROXY || 'http://127.0.0.1:7897';
const GIT_ENV = {
  ...process.env,
  GIT_OPTIONAL_LOCKS: '0',
  GIT_PAGER: 'cat',
  GIT_TERMINAL_PROMPT: '0',
  HTTPS_PROXY: PROXY_URL,
  HTTP_PROXY: process.env.HTTP_PROXY || PROXY_URL,
};
const REPO_REAL_ROOT = (() => {
  try { return realpathSync(REPO_ROOT); } catch { return path.resolve(REPO_ROOT); }
})();

/** Secret/VCS paths are never exposed through the public read-only APIs. */
function isForbiddenRepoPath(relPath) {
  const normalized = String(relPath || '').replace(/\\/g, '/').replace(/^\.\//, '');
  if (!normalized || normalized === '.') return false;
  const parts = normalized.split('/');
  return parts.some((part) => part === '.git') ||
    parts.some((part) => /^\.env(?:\.|$)/i.test(part));
}

/** Lexical containment for paths that may not exist yet (writes). */
function resolveInsideRepo(relPath) {
  const rel = safeRelPath(relPath);
  if (!rel || isForbiddenRepoPath(rel)) return null;
  const abs = path.resolve(REPO_ROOT, rel);
  if (abs !== REPO_ROOT && !abs.startsWith(REPO_ROOT + path.sep)) return null;
  return { rel, abs };
}

/** Real-path containment for reads, including existing symlink targets. */
async function resolvePublicReadPath(relPath) {
  const target = resolveInsideRepo(relPath);
  if (!target) return null;
  try {
    const real = await realpath(target.abs);
    if (real !== REPO_REAL_ROOT && !real.startsWith(REPO_REAL_ROOT + path.sep)) return null;
  } catch {
    // Missing paths are allowed to reach the normal not-found error handling.
  }
  return target;
}

function isPublicRepoPath(relPath) {
  const rel = String(relPath || '').replace(/\\/g, '/').replace(/^\.\//, '');
  return !!rel && rel !== '.' && !isForbiddenRepoPath(rel) &&
    !path.posix.isAbsolute(rel) && !rel.split('/').includes('..');
}

function sanitizeSearchResult(result) {
  if (!result || !Array.isArray(result.files)) return result;
  const files = result.files.filter((f) => isPublicRepoPath(f?.path));
  const total = files.reduce((n, f) => n + (Array.isArray(f.matches) ? f.matches.length : 0), 0);
  return { ...result, files, fileCount: files.length, total };
}

function runGit(args) {
  return new Promise((resolve) => {
    const p = spawn('git', args, { cwd: REPO_ROOT, env: GIT_ENV });
    let stdout = '';
    let stderr = '';
    p.stdout.on('data', (d) => { stdout += d.toString(); });
    p.stderr.on('data', (d) => { stderr += d.toString(); });
    p.on('close', (code) => resolve({ code: code ?? -1, stdout, stderr }));
  });
}

/** Like runGit, but kills the child if it runs longer than `timeoutMs` (network ops). */
function runGitTimed(args, timeoutMs) {
  return new Promise((resolve) => {
    const p = spawn('git', args, { cwd: REPO_ROOT, env: GIT_ENV });
    let stdout = '';
    let stderr = '';
    let settled = false;
    const finish = (code) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      resolve({ code, stdout, stderr });
    };
    const timer = setTimeout(() => {
      try { p.kill('SIGKILL'); } catch { /* already gone */ }
      finish(-2);
    }, timeoutMs);
    p.stdout.on('data', (d) => { stdout += d.toString(); });
    p.stderr.on('data', (d) => { stderr += d.toString(); });
    p.on('close', (code) => finish(code ?? -1));
  });
}

/** Reject anything escaping REPO_ROOT (`..`, absolute paths, symlink tricks). */
function safeRelPath(p) {
  if (typeof p !== 'string' || p === '') return '';
  const decoded = p.startsWith('/') ? p : path.normalize(p);
  if (path.isAbsolute(decoded)) return '';
  if (decoded.startsWith('..') || decoded.includes('/../') || decoded.endsWith('/..')) return '';
  return decoded.replace(/^\.\//, '');
}

const STATUS_LABEL = {
  M: 'modified', A: 'added', D: 'deleted', R: 'renamed',
  C: 'copied', T: 'type-changed', U: 'unmerged',
};

function fileEntry(path, x, y, renameFrom) {
  const staged = x !== '.' && x !== '?';
  const unstaged = y !== '.';
  const primary = staged ? x : y;
  return {
    path,
    x: x === '.' ? '' : x,
    y: y === '.' ? '' : y,
    status: `${x}${y}`,
    label: STATUS_LABEL[primary] || 'modified',
    staged,
    unstaged,
    untracked: false,
    renameFrom: renameFrom || '',
  };
}

/** Decode git's C-quoted path form (`"a\342\202\202b"`, `\"`, `\\`, `\t`). */
export function unquoteGitPath(p) {
  const s = String(p ?? '');
  if (s.length < 2 || s[0] !== '"' || s[s.length - 1] !== '"') return s;
  const bytes = [];
  const body = s.slice(1, -1);
  for (let i = 0; i < body.length; i++) {
    const ch = body[i];
    if (ch !== '\\') {
      const cp = body.codePointAt(i);
      const text = String.fromCodePoint(cp);
      if (cp > 0xffff) i++; // consume the low surrogate too
      bytes.push(...Buffer.from(text, 'utf8'));
      continue;
    }
    const esc = body[++i];
    if (esc === undefined) break;
    switch (esc) {
      case 'a': bytes.push(7); break;
      case 'b': bytes.push(8); break;
      case 't': bytes.push(9); break;
      case 'n': bytes.push(10); break;
      case 'v': bytes.push(11); break;
      case 'f': bytes.push(12); break;
      case 'r': bytes.push(13); break;
      case '"': bytes.push(34); break;
      case '\\': bytes.push(92); break;
      default:
        if (esc >= '0' && esc <= '7') {
          let oct = esc;
          while (oct.length < 3 && body[i + 1] >= '0' && body[i + 1] <= '7') {
            oct += body[++i];
          }
          bytes.push(Number.parseInt(oct, 8) & 0xff);
        } else {
          // Unknown escape: keep the backslash and character verbatim.
          bytes.push(...Buffer.from(`\\${esc}`, 'utf8'));
        }
    }
  }
  return Buffer.from(bytes).toString('utf8');
}

/** Parse `git status --porcelain=v2 --branch` into VSCode-like groups.
 *  Accepts both newline-separated text and `-z` NUL-separated output. */
export function parseStatus(text) {
  const raw = String(text ?? '');
  const nulSeparated = raw.includes('\0');
  const records = raw.split(nulSeparated ? '\0' : '\n');
  // With -z paths are raw; otherwise C-quoted paths need decoding.
  const decodePath = (p) => (nulSeparated ? p : unquoteGitPath(p));
  let branch = '';
  let upstream = '';
  let ahead = 0;
  let behind = 0;

  const staged = [];
  const changes = [];
  const untracked = [];

  for (let i = 0; i < records.length; i++) {
    const line = records[i];
    if (!line) continue;
    if (line.startsWith('# ')) {
      const rest = line.slice(2);
      if (rest.startsWith('branch.head ')) branch = rest.slice('branch.head '.length).trim();
      else if (rest.startsWith('branch.upstream ')) upstream = rest.slice('branch.upstream '.length).trim();
      else if (rest.startsWith('branch.ab ')) {
        const m = rest.match(/\+(\d+)\s+-(\d+)/);
        if (m) { ahead = Number(m[1]); behind = Number(m[2]); }
      }
      continue;
    }
    const kind = line[0];
    if (kind === '?') {
      const p = decodePath(line.slice(2));
      const entry = { path: p, x: '', y: '', status: '??', label: 'untracked', staged: false, unstaged: true, untracked: true, renameFrom: '' };
      // VSCode lists untracked files in the CHANGES group (green "U"), so they
      // must appear in `changes` too — not only in the separate `untracked` array.
      untracked.push(entry);
      changes.push(entry);
      continue;
    }
    // Renames/copies: `2 <XY> <sub> <mH> <mI> <mW> <hH> <hI> <X><score> <path>`
    // The score field exists only on `2` lines, so the path starts at field 9.
    // With -z the original path is the next NUL record; otherwise both paths
    // are joined by a tab on the same line.
    if (kind === '2') {
      const sp = line.split(' ');
      const xy = sp[1] || '';
      const rawPath = sp.slice(9).join(' ');
      let filePath;
      let origPath = '';
      if (nulSeparated) {
        filePath = decodePath(rawPath);
        origPath = decodePath(records[++i] || '');
      } else {
        const [neu, orig] = rawPath.split('\t');
        filePath = decodePath(neu);
        origPath = decodePath(orig);
      }
      const entry = fileEntry(filePath, xy[0] || '.', xy[1] || '.', origPath);
      if (entry.staged) staged.push(entry);
      if (entry.unstaged) changes.push(entry);
      continue;
    }
    if (kind !== '1' && kind !== 'u') continue;

    // Fields: 1 <XY> <sub> <mH> <mI> <mW> <hH> <hI> <path>   (or u has more mode fields)
    // The path is the last field; for renames it is "<orig>\t<new>".
    const sp = line.split(' ');
    const xy = sp[1] || '';
    const x = xy[0] || '.';
    const y = xy[1] || '.';
    const rawPath = sp.slice(kind === 'u' ? 10 : 8).join(' ');
    let renameFrom = '';
    let filePath = rawPath;
    // A literal tab can belong to a raw (-z) filename; only newline output
    // uses a tab as the rename-source separator.
    if (!nulSeparated && rawPath.includes('\t')) {
      const [orig, neu] = rawPath.split('\t');
      renameFrom = decodePath(orig);
      filePath = decodePath(neu);
    } else {
      filePath = decodePath(rawPath);
    }
    const entry = fileEntry(filePath, x, y, renameFrom);
    if (entry.staged) staged.push(entry);
    if (entry.unstaged || entry.untracked) changes.push(entry);
  }

  return { branch, upstream, ahead, behind, staged, changes, untracked };
}

export async function getGitStatus() {
  // -z keeps paths raw (UTF-8, no C-quoting) and separates rename sources
  // from destinations with NUL records instead of tabs.
  const { code, stdout, stderr } = await runGit(['status', '--porcelain=v2', '--branch', '--untracked-files=all', '-z']);
  if (code !== 0) {
    return { ok: false, error: stderr || `git status failed (code ${code})` };
  }
  return { ok: true, root: REPO_ROOT, ...parseStatus(stdout) };
}

/**
 * Parse a unified diff into side-by-side rows.
 * Each row: { left: {no, text} | null, right: {no, text} | null, kind }
 *   kind: 'context' | 'add' | 'del' | 'mod' (paired old↔new on one row).
 */
export function parseDiffRows(raw) {
  const rows = [];
  let oldPath = '';
  let newPath = '';
  let binary = false;

  // Buffer a run of deletes/adds so we can pair them on one row (side-by-side),
  // then flush when we hit a context line or a hunk boundary.
  let del = [];
  let add = [];
  let oldNo = 0;
  let newNo = 0;

  const flush = () => {
    const n = Math.min(del.length, add.length);
    for (let i = 0; i < n; i++) {
      rows.push({ left: del[i], right: add[i], kind: 'mod' });
    }
    for (let i = n; i < del.length; i++) rows.push({ left: del[i], right: null, kind: 'del' });
    for (let i = n; i < add.length; i++) rows.push({ left: null, right: add[i], kind: 'add' });
    del = [];
    add = [];
  };

  for (const line of raw.split('\n')) {
    if (line.startsWith('diff --git ')) { flush(); continue; }
    if (line.startsWith('--- ')) { oldPath = line.slice(4); continue; }
    if (line.startsWith('+++ ')) { newPath = line.slice(4); continue; }
    if (line.startsWith('Binary files ')) { binary = true; continue; }
    if (line.startsWith('\\')) continue; // "\ No newline at end of file"
    const m = line.match(/^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/);
    if (m) {
      flush();
      oldNo = Number(m[1]);
      newNo = Number(m[3]);
      continue;
    }
    if (binary) continue;
    const c = line[0];
    if (c === '-') { del.push({ no: oldNo++, text: line.slice(1) }); }
    else if (c === '+') { add.push({ no: newNo++, text: line.slice(1) }); }
    else if (c === ' ') {
      flush();
      rows.push({ left: { no: oldNo++, text: line.slice(1) }, right: { no: newNo++, text: line.slice(1) }, kind: 'context' });
    }
  }
  flush();

  // Normalize paths: drop "a/" / "b/" prefixes and "/dev/null".
  const norm = (s) => s === '/dev/null' ? '' : s.replace(/^[ab]\//, '');
  return { oldPath: norm(oldPath), newPath: norm(newPath), rows, binary };
}

/** Diff one file. staged=true → index vs HEAD; false → worktree vs index. */
export async function getGitDiff(relPath, staged = false) {
  const target = await resolvePublicReadPath(relPath);
  if (!target) return { ok: false, error: 'invalid path' };
  const p = target.rel;

  // Untracked files have no index entry → show the whole file as added.
  const stat = await getGitStatus();
  const isUntracked = stat.ok && stat.untracked.some((f) => f.path === p);

  let raw = '';
  if (isUntracked && !staged) {
    const r = await runGit(['diff', '--no-index', '--', '/dev/null', p]);
    raw = r.stdout; // exit code 1 is normal for --no-index
  } else {
    // --unified=999999 includes ALL unchanged lines (leading, inter-hunk, and
    // trailing) so the frontend can collapse them into "N hidden lines" folds
    // (VSCode-style). The default -U3 only keeps 3 lines of context, which
    // silently drops line 1 and everything beyond the first/last change.
    // --inter-hunk-context guarantees adjacent hunks merge into one stream.
    const args = staged
      ? ['diff', '--cached', '--unified=999999', '--inter-hunk-context=999999', '--', p]
      : ['diff', '--unified=999999', '--inter-hunk-context=999999', '--', p];
    const r = await runGit(args);
    raw = r.stdout;
    if (!raw && r.stderr) return { ok: false, error: r.stderr };
  }

  const parsed = parseDiffRows(raw);
  return { ok: true, path: p, staged, raw, ...parsed };
}

/* ------------------------------------------------------------------ *
 * Write actions (mirror VSCode's Source Control panel).
 * All paths go through safeRelPath(); args are passed as an array to
 * spawn(), so there is no shell-injection surface.
 * ------------------------------------------------------------------ */

function okOr(r, label) {
  return r.code === 0
    ? { ok: true }
    : { ok: false, error: (r.stderr || r.stdout || `${label} failed`).trim() || `${label} failed (code ${r.code})` };
}

/**
 * Write `content` to a worktree file (used by the editable right side of the
 * diff editor, VSCode-style). Path is validated against REPO_ROOT; parent
 * directories are created as needed. Returns { ok } / { ok:false, error }.
 */
export async function writeFileContent(relPath, content) {
  const target = resolveInsideRepo(relPath);
  if (!target) return { ok: false, error: 'invalid path' };
  const { rel: p, abs } = target;
  try {
    await mkdir(path.dirname(abs), { recursive: true });
    await fsWriteFile(abs, String(content ?? ''), 'utf8');
    return { ok: true };
  } catch (e) {
    return { ok: false, error: String(e?.message || e) };
  }
}

function escapeGitignorePath(relPath) {
  return relPath.split('/').map((part) => part.replace(/[\\#!*?[\]]/g, '\\$&')).join('/');
}

/** Append one root-anchored path to the repository .gitignore. */
export async function addToGitignore(relPath, isDirectory = false) {
  const p = safeRelPath(String(relPath ?? ''));
  if (!p || p === '.gitignore' || p.split('/').includes('.git') || /[\r\n\0]/.test(p)) {
    return { ok: false, error: 'invalid path' };
  }
  const pattern = '/' + escapeGitignorePath(p) + (isDirectory ? '/' : '');
  const abs = path.join(REPO_ROOT, '.gitignore');
  let current = '';
  try { current = await readFile(abs, 'utf8'); } catch (e) {
    if (e?.code !== 'ENOENT') return { ok: false, error: String(e?.message || e) };
  }
  const existing = new Set(current.split(/\r?\n/).map((line) => line.trim()));
  const alternatives = new Set([
    pattern, pattern.replace(/^\//, ''),
    pattern.replace(/\/$/, ''), pattern.replace(/^\//, '').replace(/\/$/, ''),
  ]);
  for (const line of existing) {
    if (alternatives.has(line)) return { ok: true, changed: false, pattern };
  }
  try {
    const prefix = current && !current.endsWith('\n') ? '\n' : '';
    await fsWriteFile(abs, current + prefix + pattern + '\n', 'utf8');
    return { ok: true, changed: true, pattern };
  } catch (e) {
    return { ok: false, error: String(e?.message || e) };
  }
}

/** List non-hidden files directly inside `relDir` (breadcrumb filename dropdown). */
export async function listDirFiles(relDir) {
  const rawDir = String(relDir ?? '');
  const dir = safeRelPath(rawDir);
  if (rawDir && !dir || isForbiddenRepoPath(dir)) return { ok: false, error: 'invalid path' };
  const abs = path.resolve(REPO_ROOT, dir || '.');
  if (abs !== REPO_ROOT && !abs.startsWith(REPO_ROOT + path.sep)) {
    return { ok: false, error: 'invalid path' };
  }
  try {
    const real = await realpath(abs);
    if (real !== REPO_REAL_ROOT && !real.startsWith(REPO_REAL_ROOT + path.sep)) {
      return { ok: false, error: 'invalid path' };
    }
    const entries = await readdir(abs, { withFileTypes: true });
    const files = entries
      .filter((e) => e.isFile() && !e.name.startsWith('.') && !isForbiddenRepoPath(e.name))
      .map((e) => e.name)
      .sort((a, b) => a.localeCompare(b));
    const dirs = entries
      .filter((e) => e.isDirectory() && !e.name.startsWith('.') && !isForbiddenRepoPath(e.name))
      .map((e) => e.name)
      .sort((a, b) => a.localeCompare(b));
    return { ok: true, dir, files, dirs };
  } catch (e) {
    return { ok: false, error: String(e?.message || e) };
  }
}

/**
 * Explorer tree listing: unlike listDirFiles() this keeps dotfiles (VSCode shows
 * .gitattributes/.gitignore) and skips only `.git`. Returns folders first.
 */
export async function listExplorerDir(relDir) {
  const rawDir = String(relDir ?? '');
  const dir = safeRelPath(rawDir);
  if (rawDir && !dir) return { ok: false, error: 'invalid path' };
  const abs = path.resolve(REPO_ROOT, dir || '.');
  if (abs !== REPO_ROOT && !abs.startsWith(REPO_ROOT + path.sep) || isForbiddenRepoPath(dir)) {
    return { ok: false, error: 'invalid path' };
  }
  try {
    const real = await realpath(abs);
    if (real !== REPO_REAL_ROOT && !real.startsWith(REPO_REAL_ROOT + path.sep)) {
      return { ok: false, error: 'invalid path' };
    }
  } catch { /* normal missing-directory error below */ }
  const distro = process.env.WSL_DISTRO_NAME || '';
  // VSCode window title style: "lean [WSL: Ubuntu-22.04]" (WSL_DISTRO_NAME is lowercase).
  const niceDistro = distro ? distro.charAt(0).toUpperCase() + distro.slice(1) : '';
  const rootName = distro
    ? `${path.basename(REPO_ROOT)} [WSL: ${niceDistro}]`
    : path.basename(REPO_ROOT);
  try {
    const dirents = await readdir(abs, { withFileTypes: true });
    const entries = dirents
      .filter((e) => !isForbiddenRepoPath(e.name) && (e.isDirectory() || e.isFile()))
      .map((e) => ({
        name: e.name,
        path: dir ? `${dir}/${e.name}` : e.name,
        dir: e.isDirectory(),
        ignored: false,
      }))
      .sort((a, b) => (a.dir === b.dir ? a.name.localeCompare(b.name) : a.dir ? -1 : 1));
    // VSCode greys out git-ignored paths; ask git once for the whole folder.
    if (entries.length) {
      const r = await runGit(['check-ignore', '--', ...entries.map((e) => e.path)]);
      if (r.code === 0) {
        const ignored = new Set(r.stdout.split('\n').filter(Boolean));
        for (const e of entries) e.ignored = ignored.has(e.path);
      }
    }
    return { ok: true, dir, entries, rootName };
  } catch (e) {
    return { ok: false, error: String(e?.message || e) };
  }
}

/** Batch existence check for open editors (VSCode strikes through deleted files). */
export async function pathsExist(paths) {
  const out = {};
  for (const p of (Array.isArray(paths) ? paths : [])) {
    const key = String(p ?? '');
    const target = await resolvePublicReadPath(key);
    if (!target) { out[key] = false; continue; }
    try {
      await stat(target.abs);
      out[key] = true;
    } catch {
      out[key] = false;
    }
  }
  return { ok: true, exists: out };
}

/** Pad a git status label to the column git uses in COMMIT_EDITMSG. */
function commitLabel(label) {
  return label.padEnd(12, ' ');
}

/** Staged changes as COMMIT_EDITMSG-style lines ("modified:   path", ...). */
async function stagedNameStatusLines() {
  // -z: status, source path, then destination path for rename/copy records.
  const { stdout } = await runGit(['diff', '--cached', '--name-status', '-M', '-z']);
  const records = stdout.split('\0');
  const out = [];
  for (let i = 0; i < records.length; i++) {
    const code = (records[i] || '').trim();
    if (!code) continue;
    if (code.startsWith('R') || code.startsWith('C')) {
      const oldPath = records[++i] || '';
      const newPath = records[++i] || '';
      const label = code.startsWith('R') ? 'renamed:' : 'copied:';
      out.push(`${commitLabel(label)}${oldPath} -> ${newPath}`);
    } else {
      const p = records[++i] || '';
      const label = { A: 'new file:', M: 'modified:', D: 'deleted:', T: 'typechange:' }[code[0]];
      if (label && p) out.push(`${commitLabel(label)}${p}`);
    }
  }
  return out;
}

/** Working-tree changes (used when nothing is staged yet). */
async function worktreeNameStatusLines() {
  // -z keeps non-ASCII/special paths raw; rename/copy source follows as an
  // extra NUL record after the destination.
  const { stdout } = await runGit(['status', '--porcelain', '-M', '-uall', '-z']);
  const records = stdout.split('\0');
  const out = [];
  for (let i = 0; i < records.length; i++) {
    const raw = records[i] || '';
    if (raw.length < 4) continue;
    const xy = raw.slice(0, 2);
    const rest = raw.slice(3);
    if (xy === '??') { out.push(`${commitLabel('new file:')}${rest}`); continue; }
    if (xy.includes('R') || xy.includes('C')) {
      const oldPath = records[++i] || '';
      const label = xy.includes('R') ? 'renamed:' : 'copied:';
      out.push(`${commitLabel(label)}${oldPath} -> ${rest}`);
      continue;
    }
    const x = xy[0] !== ' ' ? xy[0] : xy[1];
    const label = { A: 'new file:', M: 'modified:', D: 'deleted:', T: 'typechange:' }[x];
    if (label) out.push(`${commitLabel(label)}${rest}`);
  }
  return out;
}

/**
 * Create (or keep) the temporary commit-message file used when committing with
 * an empty message — same file and template real VSCode / `git commit` uses.
 */
export async function ensureCommitMsgTemplate() {
  const rel = '.git/COMMIT_EDITMSG';
  const abs = path.resolve(REPO_ROOT, rel);
  let existing = '';
  try { existing = await readFile(abs, 'utf8'); } catch { /* new file */ }
  let branch = 'HEAD';
  let upstream = '';
  let ahead = 0;
  let behind = 0;
  try {
    const st = await getGitStatus();
    branch = st.branch || 'HEAD';
    upstream = st.upstream || '';
    ahead = st.ahead || 0;
    behind = st.behind || 0;
  } catch { /* no git info */ }
  // Keep an existing draft (non-comment text) so a retry doesn't clobber it.
  const draft = existing.split('\n').filter((l) => !l.trim().startsWith('#')).join('\n').trim();
  if (!draft) {
    const lines = [
      '',
      '# Please enter the commit message for your changes. Lines starting',
      "# with '#' will be ignored, and an empty message aborts the commit.",
      '#',
      `# On branch ${branch}`,
    ];
    if (upstream) {
      if (!ahead && !behind) lines.push(`# Your branch is up to date with '${upstream}'.`);
      else if (ahead && !behind) lines.push(`# Your branch is ahead of '${upstream}' by ${ahead} commit${ahead === 1 ? '' : 's'}.`);
      else if (behind && !ahead) lines.push(`# Your branch is behind '${upstream}' by ${behind} commit${behind === 1 ? '' : 's'}, and can be fast-forwarded.`);
      else lines.push(`# Your branch and '${upstream}' have diverged,`, `# and have ${ahead} and ${behind} different commits each, respectively.`);
    }
    lines.push('#');
    let entries = await stagedNameStatusLines();
    if (!entries.length) entries = await worktreeNameStatusLines();
    if (entries.length) {
      lines.push('# Changes to be committed:');
      for (const e of entries.slice(0, 100)) lines.push(`#\t${e}`);
    }
    lines.push('#');
    await mkdir(path.dirname(abs), { recursive: true });
    await fsWriteFile(abs, lines.join('\n') + '\n', 'utf8');
  }
  return { ok: true, path: rel };
}

/** Lean module name → worktree-relative source path ("A.B.c" → "A/B/c.lean"). */
export function leanModuleToPath(moduleName) {
  const parts = [];
  let part = '';
  let escaped = false;
  for (const ch of String(moduleName ?? '')) {
    if (ch === '«') { escaped = true; continue; }
    if (ch === '»') { escaped = false; continue; }
    if (ch === '.' && !escaped) { parts.push(part); part = ''; continue; }
    part += ch;
  }
  if (part) parts.push(part);
  return parts.length ? parts.join('/') + '.lean' : '';
}

/**
 * Resolve an imported Lean module to a source file: first this project's own
 * sources, then every Lake dependency checked out under `.lake/packages/<pkg>`.
 * Returns the worktree-relative path so the client can open it directly.
 */
export async function findLeanModule(moduleName) {
  const rel = leanModuleToPath(moduleName);
  if (!rel) return { ok: false, error: 'invalid module name' };
  const candidates = [rel];
  try {
    const pkgs = await readdir(path.join(REPO_ROOT, '.lake', 'packages'));
    for (const name of pkgs) {
      candidates.push(path.posix.join('.lake/packages', name, rel));
    }
  } catch { /* no .lake/packages directory */ }
  for (const candidate of candidates) {
    try {
      if ((await stat(path.join(REPO_ROOT, candidate))).isFile()) {
        return { ok: true, path: candidate };
      }
    } catch { /* keep looking */ }
  }
  return { ok: false, error: `not found: ${rel}` };
}

/** Read a worktree file (single-editor view for files with no git changes). */
export async function readFileContent(relPath) {
  const target = await resolvePublicReadPath(String(relPath ?? ''));
  if (!target) return { ok: false, error: 'invalid path' };
  const { rel: p, abs } = target;
  try {
    const content = await readFile(abs, 'utf8');
    return { ok: true, path: p, content };
  } catch (e) {
    return { ok: false, error: String(e?.message || e) };
  }
}

/** Permanently delete a worktree file or directory (never touches the index). */
export async function deleteExplorerPath(relPath) {
  const target = resolveInsideRepo(String(relPath ?? ''));
  // resolveInsideRepo allows "." lexically; deleting the checkout root does not.
  if (!target || target.rel === '.' || target.abs === REPO_ROOT) {
    return { ok: false, error: 'invalid path', status: 400 };
  }
  const { rel, abs } = target;
  let info;
  try {
    info = await stat(abs);
  } catch (e) {
    if (e?.code === 'ENOENT') {
      return { ok: false, error: `no such file or directory: ${rel}`, status: 404 };
    }
    return { ok: false, error: String(e?.message || e), status: 400 };
  }
  // Reject paths whose real location (including intermediate symlinks) leaves
  // the checkout. `rm` itself does not follow symlinked directories.
  try {
    const real = await realpath(abs);
    if (real !== REPO_REAL_ROOT && !real.startsWith(REPO_REAL_ROOT + path.sep)) {
      return { ok: false, error: 'invalid path', status: 400 };
    }
  } catch (e) {
    return { ok: false, error: String(e?.message || e), status: 500 };
  }
  if (!info.isFile() && !info.isDirectory()) {
    return { ok: false, error: `unsupported file type: ${rel}`, status: 400 };
  }
  try {
    await rm(abs, { recursive: true, force: false });
    return { ok: true, path: rel };
  } catch (e) {
    if (e?.code === 'ENOENT') {
      return { ok: false, error: `no such file or directory: ${rel}`, status: 404 };
    }
    return { ok: false, error: String(e?.message || e), status: 500 };
  }
}

/** Per-line blame (author + commit time + summary) for the status bar. */
export async function getGitBlame(relPath) {
  const target = await resolvePublicReadPath(String(relPath ?? ''));
  if (!target) return { ok: false, error: 'invalid path', lines: {} };
  const p = target.rel;
  const { code, stdout, stderr } = await runGit(['blame', '--line-porcelain', '--', p]);
  if (code !== 0) return { ok: false, error: stderr.trim() || 'blame failed', lines: {} };
  const lines = {};
  let cur = null;
  let finalLine = 0;
  for (const raw of stdout.split('\n')) {
    if (raw === '') continue;
    if (raw[0] === '\t') { // content line ends the block for the current final line
      if (cur && finalLine) lines[finalLine] = cur;
      cur = null;
      continue;
    }
    const m = raw.match(/^([0-9a-f]{40}) \d+ (\d+)/);
    if (m) {
      finalLine = Number(m[2]);
      cur = { commit: m[1], author: '', time: 0, summary: '' };
      continue;
    }
    if (!cur) continue;
    if (raw.startsWith('author ')) cur.author = raw.slice(7);
    else if (raw.startsWith('author-time ')) cur.time = Number(raw.slice(12));
    else if (raw.startsWith('summary ')) cur.summary = raw.slice(8);
  }
  return { ok: true, lines };
}

/** Stage a single file (worktree → index). Works for modified and untracked. */
export async function stageFile(relPath) {
  const p = safeRelPath(relPath);
  if (!p) return { ok: false, error: 'invalid path' };
  return okOr(await runGit(['add', '--', p]), 'git add');
}

/** Unstage a single file (index → HEAD), keeping worktree changes. */
export async function unstageFile(relPath) {
  const p = safeRelPath(relPath);
  if (!p) return { ok: false, error: 'invalid path' };
  return okOr(await runGit(['restore', '--staged', '--', p]), 'git restore --staged');
}

/** Stage every worktree change + untracked file (git add -A). */
export async function stageAll() {
  return okOr(await runGit(['add', '-A']), 'git add -A');
}

/** Unstage everything (mixed reset), keeping the worktree intact. */
export async function unstageAll() {
  return okOr(await runGit(['reset']), 'git reset');
}

/**
 * Discard unstaged changes for one file or directory.
 *   - untracked path → `git clean -fd -- <path>` (delete it)
 *   - tracked path   → restore the worktree from HEAD (index left untouched)
 * A directory can contain both, so run both operations there.
 */
export async function discardFile(relPath) {
  const p = safeRelPath(relPath);
  if (!p) return { ok: false, error: 'invalid path' };
  const abs = path.resolve(REPO_ROOT, p);
  let isDirectory = false;
  try { isDirectory = (await stat(abs)).isDirectory(); } catch { /* missing → let git report it */ }
  const statResult = await getGitStatus();
  const underPath = (f) => f.path === p || (isDirectory && f.path.startsWith(p + '/'));
  const untracked = statResult.ok && statResult.untracked.some(underPath);
  const trackedWorktree = statResult.ok
    && statResult.changes.some((f) => !f.untracked && underPath(f));
  if (isDirectory) {
    if (trackedWorktree) {
      const restored = await runGit(['restore', '--source=HEAD', '--worktree', '--', p]);
      if (restored.code !== 0) return okOr(restored, 'git restore');
    }
    if (untracked) return okOr(await runGit(['clean', '-fd', '--', p]), 'git clean');
    return { ok: true };
  }
  const isUntracked = statResult.ok && statResult.untracked.some((f) => f.path === p);
  const r = isUntracked
    ? await runGit(['clean', '-fd', '--', p])
    : await runGit(['restore', '--source=HEAD', '--worktree', '--', p]);
  return okOr(r, 'discard');
}

/** Discard ALL unstaged changes (restore tracked from HEAD + clean untracked). */
export async function discardAll() {
  const r1 = await runGit(['restore', '--source=HEAD', '--worktree', ':/']);
  if (r1.code !== 0) return okOr(r1, 'git restore');
  const r2 = await runGit(['clean', '-fd']);
  return okOr(r2, 'git clean');
}

/**
 * Commit the currently-staged changes with `message`.
 * Returns { ok, branch, commit } on success. An empty message or "nothing
 * staged" is reported as an error rather than silently creating a commit.
 */
export async function commit(message, amend = false) {
  const msg = String(message ?? '').trim();
  if (!msg) return { ok: false, error: 'commit message is empty' };
  const args = amend ? ['commit', '--amend', '-m', msg] : ['commit', '-m', msg];
  const r = await runGit(args);
  if (r.code !== 0) {
    const both = (r.stdout + r.stderr).toLowerCase();
    if (/nothing (added )?to commit|no changes added|nothing to commit/i.test(both)) {
      return { ok: false, error: 'nothing staged to commit' };
    }
    return { ok: false, error: (r.stderr || r.stdout || `commit failed (code ${r.code})`).trim() };
  }
  const m = r.stdout.match(/\[([^\]]+?)\s+([0-9a-f]{7,})\]/);
  return { ok: true, branch: m?.[1] || '', commit: m?.[2] || '' };
}

/** Push the current branch to its upstream remote (`git push`). */
export async function push() {
  // HTTP/2 to GitHub can fail here ("stream not closed cleanly"); HTTP/1.1 works.
  // Network can also hang indefinitely, so cap it and report instead of blocking.
  const r = await runGitTimed(['-c', 'http.version=HTTP/1.1', 'push'], 60000);
  if (r.code === -2) {
    return { ok: false, error: 'push timed out after 60s — cannot reach the remote' };
  }
  if (r.code !== 0) {
    return { ok: false, error: (r.stderr || r.stdout || `push failed (code ${r.code})`).trim() };
  }
  return { ok: true };
}

/* ---------- Web UI settings (.vscode/frontend.json) ----------
 * Persists layout/UI toggles (panel/sidebar sizes, tree view, folds, split
 * position) the way VSCode stores its workspace settings. The file is
 * gitignored, so it is per-checkout and never committed.
 */

const WEB_SETTINGS_PATH = path.join(REPO_ROOT, '.vscode', 'frontend.json');

const SETTING_DEFAULTS = {
  activity: 'scm',
  panelOpen: false,
  panelHeight: 220,
  panelMaximized: false,
  sidebarWidth: 320,
  viewAsTree: false,
  showWhitespace: false,
  foldsCollapsed: false,
  stagedOpen: true,
  changesOpen: true,
  openEditorsOpen: false,
  leftPanePct: 50,
  searchHistory: [],
  // In-editor find (Ctrl+F) queries, newest first, max 50.
  findHistory: [],
  searchDetailsOpen: false,
  // Current sidebar query/criteria (results are re-run after restore).
  searchSidebar: null,
  openFile: null,
  openFiles: [],
  previewFile: null,
  activeTab: null,
  // Search editors are editor tabs too: persist each query + its search options.
  searchEditors: [],
  searchEditorActiveId: null,
  openCursorOffset: 0,
};

/** Keep only known keys whose value has the same primitive type as the default. */
function sanitizeSettings(raw) {
  const out = {};
  if (!raw || typeof raw !== 'object') return out;
  for (const [key, def] of Object.entries(SETTING_DEFAULTS)) {
    const v = raw[key];
    if (key === 'searchHistory') {
      if (Array.isArray(v)) out[key] = v.filter((x) => typeof x === 'string' && x.trim()).slice(0, 50);
      continue;
    }
    if (key === 'findHistory') {
      // Non-empty strings only, newest-first order kept, duplicates dropped.
      if (Array.isArray(v)) {
        const seen = new Set();
        const list = [];
        for (const x of v) {
          if (typeof x !== 'string' || !x.trim() || seen.has(x)) continue;
          seen.add(x);
          list.push(x);
          if (list.length >= 50) break;
        }
        out[key] = list;
      }
      continue;
    }
    if (key === 'searchSidebar') {
      if (v === null) { out[key] = null; continue; }
      if (v && typeof v === 'object') {
        const str = (x) => typeof x === 'string' ? x : '';
        out[key] = {
          query: str(v.query),
          replaceQuery: str(v.replaceQuery),
          replaceOpen: !!v.replaceOpen,
          preserveCase: !!v.preserveCase,
          caseSensitive: !!v.caseSensitive,
          wholeWord: !!v.wholeWord,
          regex: !!v.regex,
          include: str(v.include),
          exclude: str(v.exclude),
          useExcludeSettings: v.useExcludeSettings !== false,
          onlyOpenEditors: !!v.onlyOpenEditors,
          onlyChangedFiles: !!v.onlyChangedFiles,
          viewAsTree: !!v.viewAsTree,
        };
      }
      continue;
    }
    if (key === 'openFile') {
      if (v === null) out[key] = null;
      else if (v && typeof v === 'object' && typeof v.path === 'string' && v.path) {
        out[key] = { path: v.path, staged: !!v.staged, plain: !!v.plain };
      }
      continue;
    }
    if (key === 'previewFile') {
      if (v === null) out[key] = null;
      else if (v && typeof v === 'object' && typeof v.path === 'string' && v.path) {
        out[key] = { path: v.path, staged: !!v.staged };
      }
      continue;
    }
    if (key === 'openFiles') {
      if (Array.isArray(v)) out[key] = v.filter((p) => typeof p === 'string' && p).slice(0, 30);
      continue;
    }
    if (key === 'activeTab') {
      if (v === null) out[key] = null;
      else if (v && typeof v === 'object' && typeof v.path === 'string' && v.path) {
        out[key] = { kind: v.kind === 'plain' ? 'plain' : 'preview', path: v.path };
      }
      continue;
    }
    if (key === 'searchEditors') {
      if (Array.isArray(v)) {
        out[key] = v
          .filter((e) => e && typeof e === 'object' && typeof e.query === 'string' && e.query.trim())
          .slice(0, 10)
          .map((e, i) => {
            const o = (e.options && typeof e.options === 'object') ? e.options : {};
            return {
              id: (typeof e.id === 'string' && e.id) ? e.id : `se-${i + 1}`,
              query: e.query,
              options: {
                caseSensitive: !!o.caseSensitive,
                wholeWord: !!o.wholeWord,
                regex: !!o.regex,
                include: typeof o.include === 'string' ? o.include : '',
                exclude: typeof o.exclude === 'string' ? o.exclude : '',
                useExcludeSettings: o.useExcludeSettings !== false,
                onlyOpenEditors: !!o.onlyOpenEditors,
                onlyChangedFiles: !!o.onlyChangedFiles,
              },
            };
          });
      }
      continue;
    }
    if (key === 'searchEditorActiveId') {
      if (v === null || (typeof v === 'string' && v)) out[key] = v;
      continue;
    }
    if (key === 'activity') {
      // '' = sidebar hidden (Ctrl+B), otherwise the last visible view.
      if (v === '' || v === 'explorer' || v === 'search' || v === 'scm') out[key] = v;
      continue;
    }
    if (v !== null && typeof v === typeof def) out[key] = v;
  }
  return out;
}

export async function getVscodeSettings() {
  let stored = {};
  try {
    stored = JSON.parse(await readFile(WEB_SETTINGS_PATH, 'utf8'));
  } catch { /* missing or invalid file → defaults */ }
  return { ok: true, settings: { ...SETTING_DEFAULTS, ...sanitizeSettings(stored) } };
}

export async function saveVscodeSettings(patch) {
  const { settings } = await getVscodeSettings();
  const next = { ...settings, ...sanitizeSettings(patch) };
  try {
    await mkdir(path.dirname(WEB_SETTINGS_PATH), { recursive: true });
    await fsWriteFile(WEB_SETTINGS_PATH, JSON.stringify(next, null, 2) + '\n', 'utf8');
    return { ok: true, settings: next };
  } catch (e) {
    return { ok: false, error: String(e?.message || e) };
  }
}

/* ---------- Integrated terminal (bottom panel) ---------- */

const TERM_TIMEOUT_MS = 30000;
const TERM_MAX_OUTPUT = 200000;
// PM2 runs 4 cluster workers, so the session cwd must live outside the process
// (in-memory Maps would make `cd` appear to work only on some requests).
const TERM_SESSION_DIR = path.join(os.tmpdir(), 'lean-terminal-sessions');

function termSessionKey(sid) {
  return String(sid || 'default').replace(/[^A-Za-z0-9_-]/g, '');
}

async function readTermCwd(key) {
  try {
    const v = (await readFile(path.join(TERM_SESSION_DIR, key), 'utf8')).trim();
    if (v && path.isAbsolute(v)) return v;
  } catch { /* no session yet */ }
  return REPO_ROOT;
}

async function writeTermCwd(key, dir) {
  try {
    await mkdir(TERM_SESSION_DIR, { recursive: true });
    await fsWriteFile(path.join(TERM_SESSION_DIR, key), dir, 'utf8');
  } catch { /* non-fatal: next command starts from the repo root */ }
}

/** user@HOST and the starting directory, for the terminal prompt. */
export function getTerminalInfo() {
  return { user: os.userInfo().username, host: os.hostname(), cwd: REPO_ROOT };
}

/** Print a path the way bash PS1 would: ~ for the home directory. */
function displayCwd(dir) {
  const home = os.homedir();
  return dir === home || dir.startsWith(home + path.sep) ? '~' + dir.slice(home.length) : dir;
}

/**
 * Run one command in the session's directory (bottom-panel terminal).
 * `cd` is handled in-process so the session keeps a persistent working directory.
 */
export async function runTerminalCommand(sid, cmd) {
  const key = termSessionKey(sid);
  const cwd = await readTermCwd(key);
  const input = String(cmd ?? '');

  const cdMatch = input.trim().match(/^cd(?:\s+(.*))?$/);
  if (cdMatch) {
    const arg = (cdMatch[1] || '').trim().replace(/^(['"])(.*)\1$/, '$2');
    let target;
    if (!arg) target = os.homedir();
    else if (arg === '~' || arg.startsWith('~/')) target = path.join(os.homedir(), arg.slice(1));
    else target = path.resolve(cwd, arg);
    try {
      const st = await stat(target);
      if (!st.isDirectory()) return { ok: false, cwd, output: `cd: not a directory: ${arg}` };
      await writeTermCwd(key, target);
      return { ok: true, cwd: target, output: '', cwdDisplay: displayCwd(target) };
    } catch {
      return { ok: false, cwd, output: `cd: no such file or directory: ${arg}` };
    }
  }

  return new Promise((resolve) => {
    const child = spawn('/bin/bash', ['-lc', input], {
      cwd,
      env: { ...process.env, TERM: 'xterm-256color', GIT_PAGER: 'cat' },
    });
    let out = '';
    let settled = false;
    const finish = (code, note) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      if (note) out += note;
      resolve({ ok: code === 0, cwd, code, output: out.slice(0, TERM_MAX_OUTPUT), cwdDisplay: displayCwd(cwd) });
    };
    const timer = setTimeout(() => {
      try { child.kill('SIGKILL'); } catch { /* already gone */ }
      finish(-1, `\n[command timed out after ${TERM_TIMEOUT_MS / 1000}s]`);
    }, TERM_TIMEOUT_MS);
    child.stdout.on('data', (d) => { out += d.toString(); });
    child.stderr.on('data', (d) => { out += d.toString(); });
    child.on('error', (e) => finish(-1, String(e?.message || e)));
    child.on('close', (code) => finish(code ?? -1));
  });
}

/* ---- VSCode-like Search view ---- */
const SEARCH_MAX_MATCH_FILES = 200;
const SEARCH_MAX_MATCHES_PER_FILE = 20;
const SEARCH_MAX_TOTAL_MATCHES = 500;

/**
 * Locate the standalone ripgrep installed as a project dependency. This keeps
 * search/definition lookup independent of any VS Code installation.
 * `RG_PATH` and a system `rg` remain explicit overrides.
 */
let rgPathCache;
export function findRipgrep() {
  if (rgPathCache !== undefined) return rgPathCache;
  if (process.env.RG_PATH && existsSync(process.env.RG_PATH)) {
    rgPathCache = process.env.RG_PATH;
    return rgPathCache;
  }

  const binaryName = process.platform === 'win32' ? 'rg.exe' : 'rg';
  const platformPkg = `@vscode/ripgrep-${process.platform}-${process.arch}`;
  try {
    const bundled = require.resolve(`${platformPkg}/bin/${binaryName}`);
    if (existsSync(bundled)) {
      rgPathCache = bundled;
      return rgPathCache;
    }
  } catch { /* optional platform package not installed */ }

  // Backwards compatibility for checkouts installed before @vscode/ripgrep
  // became a dependency. Prefer the VS Code copy over a missing PATH entry.
  const candidates = [];
  const binRoot = path.join(os.homedir(), '.vscode-server', 'bin');
  const platArch = `${process.platform}-${process.arch}`;
  try {
    for (const commit of readdirSync(binRoot)) {
      candidates.push(path.join(binRoot, commit, 'node_modules', '@vscode', 'ripgrep-universal', 'bin', platArch, 'rg'));
      candidates.push(path.join(binRoot, commit, 'node_modules', '@vscode', 'ripgrep', 'bin', 'rg'));
    }
  } catch { /* no VS Code server install */ }
  rgPathCache = candidates.find((p) => { try { return existsSync(p); } catch { return false; } }) || 'rg';
  return rgPathCache;
}

function runRg(bin, args) {
  return new Promise((resolve) => {
    let p;
    try { p = spawn(bin, args, { cwd: REPO_ROOT }); } catch (e) { resolve({ code: -1, stdout: '', stderr: String(e?.message || e) }); return; }
    let stdout = '';
    let stderr = '';
    let settled = false;
    const finish = (code) => { if (settled) return; settled = true; resolve({ code, stdout, stderr }); };
    p.on('error', (e) => { stderr += String(e?.message || e); finish(-1); });
    p.stdout.on('data', (d) => { stdout += d.toString(); });
    p.stderr.on('data', (d) => { stderr += d.toString(); });
    p.on('close', (code) => finish(code ?? -1));
  });
}

/** Split a VSCode search-details glob list: commas outside `{}` separate patterns. */
function splitGlobList(s) {
  const out = [];
  let cur = '';
  let depth = 0;
  for (const ch of String(s || '')) {
    if (ch === '{') depth += 1;
    else if (ch === '}') depth = Math.max(0, depth - 1);
    if (ch === ',' && depth === 0) {
      if (cur.trim()) out.push(cur.trim());
      cur = '';
      continue;
    }
    cur += ch;
  }
  if (cur.trim()) out.push(cur.trim());
  return out;
}

/**
 * VSCode "files to include" semantics: a bare name like `Def` means the path
 * contains that segment (file or directory contents), not just a file named
 * `Def`. ripgrep's `--glob Def` only matches a basename, so expand it.
 */
function expandIncludeGlob(g) {
  const pat = g.trim();
  if (!pat || pat.startsWith('!')) return pat ? [pat] : [];
  const hasSlash = pat.includes('/');
  const hasWild = /[*?[\]]/.test(pat) || pat.includes('{') || pat.includes('}');
  if (!hasWild && !hasSlash) return [pat, `${pat}/**`, `**/${pat}`, `**/${pat}/**`];
  if (!hasWild && hasSlash) return [pat, `${pat}/**`];
  return [pat];
}

/** Shared ripgrep argument list for the Search view (query + filters). */
function buildSearchArgs(q, options, extra) {
  // VSCode enables multiline matching when the regex can span lines.
  const multiline = !!options.regex && /\\[nr]/.test(q);
  const args = ['--hidden', '--no-require-git', '--crlf',
    // Never search VCS internals or environment-secret files, even when
    // "Use Exclude Settings and Ignore Files" is disabled.
    '--glob', '!.git/**',
    '--glob', '!**/.git/**',
    '--glob', '!.env',
    '--glob', '!.env.*',
    '--glob', '!**/.env',
    '--glob', '!**/.env.*',
    options.caseSensitive ? '--case-sensitive' : '--ignore-case'];
  // "Use Exclude Settings and Ignore Files" off → also search ignored files.
  if (options.noIgnore) args.push('--no-ignore');
  // files to include / files to exclude (VSCode search details).
  for (const g of splitGlobList(options.include)) {
    for (const p of expandIncludeGlob(g)) args.push('--glob', p);
  }
  for (const g of splitGlobList(options.exclude)) args.push('--glob', g.startsWith('!') ? g : `!${g}`);
  if (options.wholeWord) args.push('-w');
  args.push(...extra);
  if (options.regex) {
    args.push('--engine', 'auto');
    if (multiline) args.push('--multiline');
  } else {
    args.push('--fixed-strings');
  }
  return args;
}

/** Search via ripgrep exactly like VSCode (`--json`, `--engine auto`). */
async function searchWithRipgrep(bin, q, options) {
  const args = buildSearchArgs(q, options, ['--json']);
  args.push('--', q, '.');
  const { code, stdout, stderr } = await runRg(bin, args);
  if (code === -1) return null; // binary unusable → git-grep fallback
  if (code === 2) {
    return { ok: false, error: stderr.trim() || 'search failed', files: [], total: 0, fileCount: 0, truncated: false };
  }
  const byFile = new Map();
  let total = 0;
  let truncated = false;
  for (const raw of stdout.split('\n')) {
    if (!raw) continue;
    let ev;
    try { ev = JSON.parse(raw); } catch { continue; }
    if (ev.type !== 'match') continue;
    const d = ev.data || {};
    const p = d.path || {};
    const filePath = p.text ? p.text.replace(/^\.\//, '') : '';
    if (!filePath) continue;
    const text = ((d.lines && d.lines.text) || '').replace(/\r?\n$/, '').replace(/\r?\n/g, ' ⏎ ').trim().slice(0, 400);
    let rec = byFile.get(filePath);
    if (!rec) {
      if (byFile.size >= SEARCH_MAX_MATCH_FILES) { truncated = true; break; }
      rec = { path: filePath, matches: [] };
      byFile.set(filePath, rec);
    }
    if (rec.matches.length >= SEARCH_MAX_MATCHES_PER_FILE) continue;
    rec.matches.push({ line: Number(d.line_number) || 0, text });
    total += 1;
    if (total >= SEARCH_MAX_TOTAL_MATCHES) { truncated = true; break; }
  }
  const files = [...byFile.values()].sort((a, b) => a.path.localeCompare(b.path));
  return { ok: true, query: q, files, total, fileCount: files.length, truncated };
}

/** Fallback without ripgrep: git grep with an ERE→PCRE "auto" attempt. */
async function searchWithGitGrep(q, options) {
  const base = ['grep', '-n', '-I', '--untracked', '--no-color'];
  if (!options.caseSensitive) base.push('-i');
  if (options.wholeWord) base.push('-w');
  let { code, stdout, stderr } = await runGit([...base, options.regex ? '-E' : '-F', '-e', q]);
  // Mimic `--engine auto`: retry with PCRE2 when ERE cannot compile the pattern.
  if (options.regex && code !== 0 && code !== 1) {
    ({ code, stdout, stderr } = await runGit([...base, '-P', '-e', q]));
  }
  if (code !== 0 && code !== 1) {
    return { ok: false, error: stderr.trim() || 'search failed', files: [], total: 0, fileCount: 0, truncated: false };
  }
  const byFile = new Map();
  let total = 0;
  let truncated = false;
  for (const raw of stdout.split('\n')) {
    if (!raw) continue;
    const i = raw.indexOf(':');
    if (i < 0) continue;
    const j = raw.indexOf(':', i + 1);
    if (j < 0) continue;
    const filePath = raw.slice(0, i);
    const lineNo = Number(raw.slice(i + 1, j));
    if (!Number.isFinite(lineNo)) continue;
    let rec = byFile.get(filePath);
    if (!rec) {
      if (byFile.size >= SEARCH_MAX_MATCH_FILES) { truncated = true; break; }
      rec = { path: filePath, matches: [] };
      byFile.set(filePath, rec);
    }
    if (rec.matches.length >= SEARCH_MAX_MATCHES_PER_FILE) continue;
    rec.matches.push({ line: lineNo, text: raw.slice(j + 1).trim().slice(0, 400) });
    total += 1;
    if (total >= SEARCH_MAX_TOTAL_MATCHES) { truncated = true; break; }
  }
  const files = [...byFile.values()].sort((a, b) => a.path.localeCompare(b.path));
  return { ok: true, query: q, files, total, fileCount: files.length, truncated };
}

/** Flat list of repo files (tracked + untracked, .gitignore respected) for Ctrl+P. */
export async function listRepoFiles() {
  // -z: NUL-separated, raw UTF-8 — avoids git's default core.quotePath
  // quoting/octal-escaping of non-ASCII file names.
  const r = await runGit(['ls-files', '-z', '--cached', '--others', '--exclude-standard']);
  if (r.code !== 0) return { ok: false, error: (r.stderr || 'git ls-files failed').trim() };
  const files = [...new Set(r.stdout.split('\0').filter(isPublicRepoPath))].sort();
  // Do not truncate: this repo has ~73k tracked files, and a cap silently
  // hides paths late in the alphabet from Ctrl+P (e.g. Lemma/…).
  return { ok: true, files };
}

export async function searchRepoContent(query, options = {}) {
  const q = String(query ?? '').trim();
  if (!q) return { ok: false, error: 'empty query', files: [], total: 0, fileCount: 0, truncated: false };
  const viaRg = await searchWithRipgrep(findRipgrep(), q, options);
  if (viaRg) return sanitizeSearchResult(viaRg);
  return sanitizeSearchResult(await searchWithGitGrep(q, options));
}

/** Match the case shape of the matched text in the replacement (Preserve Case). */
function withPreservedCase(matched, replacement) {
  if (!replacement) return replacement;
  if (matched === matched.toUpperCase() && matched !== matched.toLowerCase()) return replacement.toUpperCase();
  if (/^[A-Z]/.test(matched)) return replacement.charAt(0).toUpperCase() + replacement.slice(1);
  return replacement;
}

/**
 * Replace All for the Search view: re-run the same search filters, then rewrite
 * each matching file (literal or regex, optional whole-word / preserve case).
 */
export async function replaceRepoContent(query, replacement, options = {}) {
  const q = String(query ?? '');
  if (!q) return { ok: false, error: 'empty query' };
  const bin = findRipgrep();
  if (!bin) return { ok: false, error: 'ripgrep unavailable; replace is not supported' };
  const args = buildSearchArgs(q, options, ['--files-with-matches']);
  args.push('--', q, '.');
  const r = await runRg(bin, args);
  if (r.code !== 0 && r.code !== 1) {
    return { ok: false, error: (r.stderr || 'search failed').trim() || 'search failed' };
  }

  let pattern;
  try {
    let src = options.regex ? q : q.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    if (options.wholeWord) src = `\\b(?:${src})\\b`;
    pattern = new RegExp(src, options.caseSensitive ? 'g' : 'gi');
  } catch (e) {
    return { ok: false, error: String(e?.message || e) };
  }

  const repl = String(replacement ?? '');
  let changedFiles = 0;
  let replacements = 0;
  const paths = [];
  for (const raw of r.stdout.split('\n')) {
    const p = safeRelPath(raw.trim().replace(/^\.\//, ''));
    if (!p) continue;
    const abs = path.resolve(REPO_ROOT, p);
    if (abs !== REPO_ROOT && !abs.startsWith(REPO_ROOT + path.sep)) continue;
    let text;
    try { text = await readFile(abs, 'utf8'); } catch { continue; }
    if (text.includes('\0')) continue; // binary
    let n = 0;
    const next = text.replace(pattern, (m) => {
      n += 1;
      return options.preserveCase ? withPreservedCase(m, repl) : repl;
    });
    if (!n) continue;
    await fsWriteFile(abs, next, 'utf8');
    changedFiles += 1;
    replacements += n;
    paths.push(p);
  }
  return { ok: true, changedFiles, replacements, files: paths };
}
