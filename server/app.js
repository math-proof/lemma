/**
 * Lean lemma browser — pure Node.js (reads `.lean` files, JS compiler, EJS shell).
 * Optional MySQL cache: when a `.echo.lean` file exists, load the lemma row from MySQL.
 */
import express from 'express';
import { createOcrHandler } from './ocr.js';
import { inspectType } from './typeAt.js';
import { resolveSorry } from './sorry.js';
import path from 'path';
import os from 'node:os';
import fs from 'fs/promises';
import zlib from 'node:zlib';
import {
  REPO_ROOT,
  DECL_LIBRARY_FOLDERS,
  moduleToLeanPath,
  moduleToRepoLeanPath,
  leanFilePathToModule,
  moduleToLemmaPackageDir,
  leanPathToModule,
  titleFromModule,
  readLeanFile,
  fileExists,
  dirExists,
  listLemmaPackageContents,
  stripDeclFolderPrefix,
} from './lean/modulePath.js';
import { echo2vueFromSource, render2vueFromSource } from './lean/index.js';
import { compile, LeanModule, LeanCaret } from '../server/parser/lean.js';
import { jsonForScriptEmbed } from './lean/jsonForScriptEmbed.js';
import { listLemmaTopLevelDirs } from './lean/lemmaSections.js';
import { handleExecute } from './lean/execute.js';
import { handleUnicodeLatex } from './lean/unicodeLatex.js';
import { handleDisambiguate } from './lean/disambiguate.js';
import { handleRecent } from './lean/recent.js';
import {
  leanEchoPath,
  getMysqlConfig,
  shouldLoadLemmaFromMysql,
  fetchLemmaRowFromMysql,
  fetchLemmaConclusionFromMysql,
  fetchMathlibLemmaPayloadsFromMysql,
  fetchMathlibRowByName,
  codeFromMysqlRow,
  ensureEmptyEchoFile,
  getMysqlPool,
} from './lean/fetchLemmaMysql.js';
import { replaceLemmaRow, stripEchoStructs } from './lean/replaceLemmaRow.js';
import { refreshLemmaCacheIfStale } from './lean/refreshLemmaCache.js';
import { buildNewTheoremCodeFromMathlibRow } from './lean/newTheoremBootstrap.js';
import { assembleLeanSourceFromPostBody } from './lean/assembleLemmaPost.js';
import { handleDeleteLemma } from './lean/deleteLemma.js';
import { handleDeletePackage } from './lean/deletePackage.js';
import { handleRenameLemma } from './lean/renameLemma.js';
import { handleRebuildFingerprint } from './lean/rebuildFingerprint.js';
import { handleFingerprint } from './lean/fingerprintLookup.js';
import { buildSearchPayload, leanGetWantsSearch } from './lean/buildSearchPayload.js';
import { rememberPage, rankPage } from './searchRank.js';
import { resolveMissingModuleRedirect } from './lean/moduleResolve.js';
import {
  establishHierarchyGraph,
  selectHierarchyFromDb,
  hierarchyPreview,
  detectCycleTraceback,
  buildHierarchyTraceback,
} from './lean/hierarchyData.js';
import { handleArxivMarkdown, handleMdListing, homeLandingHtml, homeLangFromAccept } from './lean/markdown.js';
import { handleMathlibRequest } from './lean/mathlibRequest.js';
import { getRepoStatsCached, getTheoremCountCached, getLineCountCached } from './lean/lemmaRepoStats.js';
import {
  searchLeanFilesRecursiveUnderFolder,
  FOLDER_LEAN_SEARCH_MAX_HITS,
} from './lean/folderLeanSearch.js';
import { getGitStatus, getGitDiff, stageFile, unstageFile, stageAll, unstageAll, discardFile, discardAll, commit, push, writeFileContent, addToGitignore, listDirFiles, listExplorerDir, deleteExplorerPath, pathsExist, readFileContent, getGitBlame, getTerminalInfo, runTerminalCommand, searchRepoContent, replaceRepoContent, ensureCommitMsgTemplate, listRepoFiles, findLeanModule } from './vscode.js';
import wsPkg from 'ws';
// ws < 8 exposes the server class as `.Server`; ws >= 8 also aliases it as
// `.WebSocketServer`. Support both so the named import works across versions.
const WebSocketServer = wsPkg.WebSocketServer || wsPkg.Server;
import { attachTerminalPty } from './terminalSocket.js';
import { killTerminalSession } from './terminalSession.js';
import { findLeanDefinition } from './lean/definitionLookup.js';

// HTTP and WebSocket terminal access require an explicit opt-in.
const TERMINAL_ENABLED = process.env.LEAN_TERMINAL === 'enabled';

const VIEWS = path.join(REPO_ROOT, 'server', 'views');

// Ctrl+P may select toolchain sources outside the checkout. External reads are
// limited to the Lean toolchain; in-repo files use api/git/file.json.
const ELAN_ROOT = path.join(os.homedir(), '.elan');
const REPO_REAL_ROOT_PROMISE = fs.realpath(REPO_ROOT).catch(() => path.resolve(REPO_ROOT));

/** True when `target` is `root` or a descendant of it (both already resolved). */
function isInsidePath(root, target) {
  return target === root || target.startsWith(root + path.sep);
}

const app = express();
const PORT = Number(process.env.PORT || 80);

const PROJECT_USER =
  process.env.LEAN_PROJECT_USER || path.basename(REPO_ROOT);

/**
 * `render2vue` / `echo2vue` still emit `error`; the `lemma` DB column and the
 * render/newTheorem Vue pages now use `meta.error`.
 * render.vue reads `meta.error` in its template, so embedded payloads must carry `meta`.
 */
function normalizeCodeMeta(code) {
  let meta = code.meta;
  if (!meta || typeof meta !== 'object' || Array.isArray(meta)) meta = {};
  if (!Array.isArray(meta.error)) meta.error = Array.isArray(code.error) ? code.error : [];
  code.meta = meta;
  if ('error' in code) delete code.error;
  return code;
}

function ensureProjectUser(req, res, next) {
  if (req.params.userSegment !== PROJECT_USER) {
    res.status(404).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
      <p>No site for user prefix <code>${escapeHtml(req.params.userSegment)}</code></p>`
    );
    return;
  }
  next();
}

app.set('view engine', 'ejs');
app.set('views', VIEWS);

function readOnlyResponse(res) {
  return res.status(403).json({ ok: false, readOnly: true, error: 'Repository is read-only.' });
}

// Reject writes before parsing request bodies. Only explicit read operations
// may use POST in production. Terminal routes retain their own 403 payload.
app.use(['/:userSegment/api', '/:userSegment/request'], (req, res, next) => {
  if (TERMINAL_ENABLED) return next();
  if (/^\/git\/commit-msg\.json\/?$/i.test(req.path)) return readOnlyResponse(res);
  if (['GET', 'HEAD', 'OPTIONS'].includes(req.method)) return next();
  if (req.method === 'POST' && /^\/(?:exists\.json|sections|disambiguate|segment_detection|hierarchy|fingerprint|conclusion|proof|terminal\/(?:new|exec))\/?$/i.test(req.path))
    return next();
  return readOnlyResponse(res);
});

// Keep image uploads out of the general JSON and form parsers.
app.post('/:userSegment/ocr', ensureProjectUser, createOcrHandler({ development: TERMINAL_ENABLED }));

app.get('/:userSegment/search/rank', ensureProjectUser, async (req, res) => {
  res.set('Cache-Control', 'no-store');
  try {
    res.json(await rankPage(req.query, PROJECT_USER));
  } catch (error) {
    console.warn('[search/rank]', error.message);
    res.status(503).json({scores: [], hits: []});
  }
});
app.use(express.urlencoded({ extended: true, limit: '50mb' }));
app.use(express.json({ limit: '2mb' }));
app.post('/:userSegment/request/typeAt', ensureProjectUser, inspectType);

const STATIC_MAX_AGE = '1h';

// HTML and JSON stay fresh. Scripts and styles keep an ETag and a short cache.
app.use((req, res, next) => {
  if (/\.(js|css|ico|png|jpe?g|gif|svg|woff2?|ttf|map|wasm)$/i.test(req.path)) return next();
  res.set('Cache-Control', 'no-store');
  next();
});

/** Gzip text responses. The host sends them uncompressed otherwise. */
app.use((req, res, next) => {
  const accept = String(req.headers['accept-encoding'] || '');
  if (req.method === 'HEAD' || req.headers.range || !/\bgzip\b/i.test(accept)) return next();
  const chunks = [];
  const origEnd = res.end;
  const origWrite = res.write;
  res.write = function (chunk, enc, cb) {
    if (typeof chunk === 'function') { cb = chunk; chunk = undefined; }
    if (chunk != null)
      chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk, typeof enc === 'string' ? enc : 'utf8'));
    if (typeof enc === 'function') enc();
    else if (typeof cb === 'function') cb();
    return true;
  };
  res.end = function (chunk, enc, cb) {
    if (typeof chunk === 'function') { cb = chunk; chunk = undefined; enc = undefined; }
    else if (typeof enc === 'function') { cb = enc; enc = undefined; }
    if (chunk != null)
      chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk, typeof enc === 'string' ? enc : 'utf8'));
    res.write = origWrite;
    res.end = origEnd;
    const body = Buffer.concat(chunks);
    const type = String(res.getHeader('Content-Type') || '');
    const compressible = /text|javascript|json|xml|svg|\+xml|wasm/.test(type);
    if (!compressible || body.length < 1024 || res.statusCode === 204 || res.statusCode === 304 || res.getHeader('Content-Encoding'))
      return origEnd.call(res, body, cb);
    zlib.gzip(body, (err, gz) => {
      if (err || gz.length >= body.length) return origEnd.call(res, body, cb);
      res.setHeader('Content-Encoding', 'gzip');
      res.removeHeader('Content-Length');
      const vary = res.getHeader('Vary');
      res.setHeader('Vary', vary ? `${vary}, Accept-Encoding` : 'Accept-Encoding');
      return origEnd.call(res, gz, cb);
    });
  };
  next();
});

/** Browsers request `/favicon.ico` at the host root, outside `/:userSegment/ico`. */
app.get('/favicon.ico', (_req, res) => {
  res.sendFile(path.join(REPO_ROOT, 'client', 'public', 'favicon.ico'));
});


app.get(['/py', '/py/'], (req, res) => res.redirect(302, `http://localhost:8080${req.originalUrl}`));

/** Lemma tree size for `website` home.md `<label id=count>` / `<label id=lines>`. */
app.get('/:userSegment/api/sorry.json', ensureProjectUser, async (req, res) => {
  res.json(await resolveSorry(req.query.module, loadLemmaVueCode));
});

app.get('/:userSegment/api/repo-stats.json', ensureProjectUser, async (_req, res) => {
  try {
    const { theoremCount, lineCount } = await getRepoStatsCached();
    res.set('Cache-Control', 'public, max-age=300');
    res.json({ theoremCount, lineCount });
  } catch (e) {
    console.error('[repo-stats]', e);
    res.set('Cache-Control', 'no-store').status(503).json({ error: 'Statistics unavailable' });
  }
});

/**
 * Explorer folder search: recursive `.lean` files under `Lemma/<folder>/`.
 * Query: `folder` = dotted module (optional, empty = all `Lemma/`), `q` = substring (name or full module).
 */
app.get('/:userSegment/api/folder-search.json', ensureProjectUser, (req, res) => {
  try {
    const folder = String(req.query.folder ?? '');
    const q = String(req.query.q ?? '');
    const hits = searchLeanFilesRecursiveUnderFolder(folder, q);
    if (process.env.NODE_ENV !== 'production') {
      res.set('Cache-Control', 'no-store');
    }
    res.json({ hits, truncated: hits.length >= FOLDER_LEAN_SEARCH_MAX_HITS });
  } catch (e) {
    console.error('[folder-search]', e);
    res.status(500).json({ error: String(e?.message || e) });
  }
});

/** Ctrl+P quick-open: flat repo file list. */
app.get('/:userSegment/api/files.json', ensureProjectUser, async (_req, res) => {
  try {
    res.json(await listRepoFiles());
  } catch (e) {
    console.error('[files]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** VSCode-like Search view: recursive literal text search across the worktree. */
app.get('/:userSegment/api/search.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await searchRepoContent(String(req.query.q ?? ''), {
      caseSensitive: String(req.query.case ?? '') === '1',
      wholeWord: String(req.query.word ?? '') === '1',
      regex: String(req.query.regex ?? '') === '1',
      include: String(req.query.inc ?? ''),
      exclude: String(req.query.exc ?? ''),
      noIgnore: String(req.query.noIgnore ?? '') === '1',
    }));
  } catch (e) {
    console.error('[search]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e), files: [], total: 0, fileCount: 0, truncated: false });
  }
});

/** VSCode Search view "Replace All": rewrite matching files in the worktree. */
app.post('/:userSegment/api/search-replace.json', ensureProjectUser, async (req, res) => {
  try {
    const b = req.body || {};
    res.json(await replaceRepoContent(String(b.q ?? ''), String(b.replace ?? ''), {
      caseSensitive: !!b.case,
      wholeWord: !!b.word,
      regex: !!b.regex,
      include: String(b.inc ?? ''),
      exclude: String(b.exc ?? ''),
      noIgnore: !!b.noIgnore,
      preserveCase: !!b.preserveCase,
    }));
  } catch (e) {
    console.error('[search-replace]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

app.get('/:userSegment/api/git/status.json', ensureProjectUser, async (_req, res) => {
  try {
    res.json(await getGitStatus());
  } catch (e) {
    console.error('[git status]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

app.get('/:userSegment/api/git/diff.json', ensureProjectUser, async (req, res) => {
  try {
    const p = String(req.query.path ?? '');
    const staged = req.query.staged === '1' || req.query.staged === 'true';
    res.json(await getGitDiff(p, staged));
  } catch (e) {
    console.error('[git diff]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Files in a folder — powers the diff breadcrumb's filename dropdown. */
app.get('/:userSegment/api/dir-list.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await listDirFiles(String(req.query.dir ?? '')));
  } catch (e) {
    console.error('[dir list]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Explorer tree (folders first, dotfiles kept, .git skipped). */
app.get('/:userSegment/api/explorer.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await listExplorerDir(String(req.query.dir ?? '')));
  } catch (e) {
    console.error('[explorer]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Permanently delete an Explorer file/folder from the worktree. */
app.post('/:userSegment/api/explorer/delete', ensureProjectUser, async (req, res) => {
  try {
    const result = await deleteExplorerPath(req.body?.path);
    if (!result.ok) {
      const status = result.status || 400;
      res.status(status).json({ ok: false, error: result.error });
      return;
    }
    res.json(result);
  } catch (e) {
    console.error('[explorer delete]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Batch existence check for open editor tabs (deleted files get struck through). */
app.post('/:userSegment/api/exists.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await pathsExist(req.body?.paths));
  } catch (e) {
    console.error('[exists]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/* ---- Integrated terminal (bottom panel, Ctrl+J) ---- */
app.get('/:userSegment/api/terminal/info.json', ensureProjectUser, (_req, res) => {
  if (!TERMINAL_ENABLED) { res.status(403).json({ ok: false, terminalDisabled: true, readOnly: true, error: 'Terminal is disabled.' }); return; }
  res.json({ ...getTerminalInfo(), enabled: true, readOnly: false });
});
app.post('/:userSegment/api/terminal/new', ensureProjectUser, async (req, res) => {
  if (!TERMINAL_ENABLED) { res.status(403).json({ ok: false, terminalDisabled: true }); return; }
  const sid = String(req.body?.sid || '');
  try {
    await killTerminalSession(sid);
    res.json({ ok: true });
  } catch (e) {
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});
app.post('/:userSegment/api/terminal/exec', ensureProjectUser, async (req, res) => {
  if (!TERMINAL_ENABLED) { res.status(403).json({ ok: false, terminalDisabled: true, error: 'Terminal is disabled.' }); return; }
  try {
    res.json(await runTerminalCommand(req.body?.sid, req.body?.cmd));
  } catch (e) {
    console.error('[terminal]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

// VSCode-style shell (Explorer / Search / Source Control). The old `/git`
// URL permanently redirects here so existing bookmarks keep working.
app.get('/:userSegment/vscode', ensureProjectUser, (_req, res) => {
  res.render('vscode', { userSegment: PROJECT_USER, title: `${path.basename(REPO_ROOT)} [WSL: Ubuntu-22.04]` });
});
app.get('/:userSegment/git', ensureProjectUser, (req, res) => {
  res.redirect(301, `/${req.params.userSegment}/vscode`);
});

/* ---- Write actions (VSCode Source Control): stage / unstage / discard / commit ---- */
app.post('/:userSegment/api/git/stage', ensureProjectUser, async (req, res) => {
  try {
    const all = req.body?.all === true || req.body?.all === 'true';
    res.json(all ? await stageAll() : await stageFile(req.body?.path));
  } catch (e) {
    console.error('[git stage]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

app.post('/:userSegment/api/git/unstage', ensureProjectUser, async (req, res) => {
  try {
    const all = req.body?.all === true || req.body?.all === 'true';
    res.json(all ? await unstageAll() : await unstageFile(req.body?.path));
  } catch (e) {
    console.error('[git unstage]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

app.post('/:userSegment/api/git/discard', ensureProjectUser, async (req, res) => {
  try {
    const all = req.body?.all === true || req.body?.all === 'true';
    res.json(all ? await discardAll() : await discardFile(req.body?.path));
  } catch (e) {
    console.error('[git discard]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

app.post('/:userSegment/api/git/commit', ensureProjectUser, async (req, res) => {
  try {
    const amend = req.body?.amend === true || req.body?.amend === 'true';
    res.json(await commit(req.body?.message, amend));
  } catch (e) {
    console.error('[git commit]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

app.post('/:userSegment/api/git/push', ensureProjectUser, async (_req, res) => {
  try {
    res.json(await push());
  } catch (e) {
    console.error('[git push]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/* Save edits made in the diff editor's (editable) right pane to the worktree. */
app.post('/:userSegment/api/git/write', ensureProjectUser, async (req, res) => {
  try {
    res.json(await writeFileContent(req.body?.path, req.body?.content));
  } catch (e) {
    console.error('[git write]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Add a changed file/folder to the repository .gitignore. */
app.post('/:userSegment/api/git/ignore', ensureProjectUser, async (req, res) => {
  try {
    const directory = req.body?.directory === true || req.body?.directory === 'true';
    res.json(await addToGitignore(req.body?.path, directory));
  } catch (e) {
    console.error('[git ignore]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Read a worktree file — single-editor view for files with no git changes. */
app.get('/:userSegment/api/git/file.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await readFileContent(String(req.query.path ?? '')));
  } catch (e) {
    console.error('[git file]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/**
 * Read an absolute toolchain file for Ctrl+P selections outside the checkout.
 * Read-only; symlinks are resolved before the ~/.elan containment check, so a
 * link cannot expose the repo or any other directory.
 */
app.get('/:userSegment/api/file/external.json', ensureProjectUser, async (req, res) => {
  const requested = String(req.query.path ?? '');
  if (!requested || !path.isAbsolute(requested)) {
    res.status(400).json({ ok: false, error: 'invalid path' });
    return;
  }
  let real;
  try {
    real = await fs.realpath(requested);
  } catch (e) {
    if (e?.code === 'ENOENT' || e?.code === 'ENOTDIR') {
      res.status(404).json({ ok: false, error: 'not found' });
      return;
    }
    res.status(400).json({ ok: false, error: 'invalid path' });
    return;
  }
  const [repoReal, elanReal] = await Promise.all([
    REPO_REAL_ROOT_PROMISE,
    fs.realpath(ELAN_ROOT).catch(() => ELAN_ROOT),
  ]);
  if (!isInsidePath(elanReal, real) || isInsidePath(repoReal, real)) {
    res.status(400).json({ ok: false, error: 'invalid path' });
    return;
  }
  try {
    const content = await fs.readFile(real, 'utf8');
    res.json({ ok: true, path: real, content });
  } catch (e) {
    if (e?.code === 'ENOENT' || e?.code === 'EISDIR' || e?.code === 'ENOTDIR') {
      res.status(404).json({ ok: false, error: 'not found' });
      return;
    }
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Resolve a Lean `import` module to a source file (workspace, then .lake/packages). */
app.get('/:userSegment/api/lean/module.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await findLeanModule(String(req.query.name ?? '')));
  } catch (e) {
    console.error('[lean module]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Resolve a qualified declaration name to a source file and line (`rg` over `*.lean`). */
app.get('/:userSegment/api/lean/definition.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await findLeanDefinition(String(req.query.name ?? ''), {
      path: req.query.path,
      line: req.query.line,
      column: req.query.column,
    }));
  } catch (e) {
    console.error('[lean definition]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Temporary commit-message editor (empty commit message → like `git commit`). */
app.get('/:userSegment/api/git/commit-msg.json', ensureProjectUser, async (_req, res) => {
  try {
    res.json(await ensureCommitMsgTemplate());
  } catch (e) {
    console.error('[git commit-msg]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/** Per-line blame for the status bar's author/time item. */
app.get('/:userSegment/api/git/blame.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await getGitBlame(String(req.query.path ?? '')));
  } catch (e) {
    console.error('[git blame]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e), lines: {} });
  }
});

/** POST → JSON array of `Lemma/` child directory names. */
app.post('/:userSegment/request/sections', ensureProjectUser, (_req, res) => {
  res.json(listLemmaTopLevelDirs());
});

/** Exact `unicode.latex` alias, e.g. `^2` → `²`. Used by the one-line search box. */
app.get('/:userSegment/request/unicode', ensureProjectUser, (req, res) => {
  handleUnicodeLatex(req, res).catch((e) => {
    console.error('[unicode]', e);
    res.json({ unicode: null });
  });
});

/** Same contract as `request/execute` (`mysql\execute`); stub when `MYSQL_HOST` unset. */
app.post('/:userSegment/request/execute', ensureProjectUser, (req, res) => {
  handleExecute(req, res).catch((e) => {
    console.error('[execute]', e);
    res.status(500).type('text/plain').send('0');
  });
});

/** Same contract as `request/mathlib` (POST `name` → JSON from Lean `Name.toJson`). */
app.post('/:userSegment/request/mathlib', ensureProjectUser, (req, res) => {
  handleMathlibRequest(req, res).catch((e) => {
    console.error('[mathlib]', e);
    res.status(500).json({ error: String(e?.message || e) });
  });
});

/** Same contract as `request/delete/lemma` (POST `package`, `lemma` → JSON `"deleted!"`). */
app.post('/:userSegment/request/delete/lemma', ensureProjectUser, (req, res) => {
  handleDeleteLemma(req, res).catch((e) => {
    console.error('[delete-lemma]', e);
    res.status(500).json({ error: String(e?.message || e) });
  });
});

/** Same contract as `request/delete/package` (POST `package`, `section` → JSON `"deleted!"`). */
app.post('/:userSegment/request/delete/package', ensureProjectUser, (req, res) => {
  handleDeletePackage(req, res).catch((e) => {
    console.error('[delete-package]', e);
    res.status(500).json({ error: String(e?.message || e) });
  });
});

/** Same contract as `request/rename` for POST `old` + `new` (dotted modules). */
app.post('/:userSegment/request/rename', ensureProjectUser, (req, res) => {
  handleRenameLemma(req, res).catch((e) => {
    console.error('[rename]', e);
    res.status(500).json({ error: String(e?.message || e) });
  });
});

/** Which top-level `Lemma/` folder contains this module. */
app.post('/:userSegment/request/disambiguate', ensureProjectUser, handleDisambiguate);

/** Recent modules by file mtime. */
app.get('/:userSegment/request/recent', ensureProjectUser, handleRecent);

/** Plain text, same as `request/count` (`select_count`). */
app.get('/:userSegment/request/count', ensureProjectUser, async (_req, res) => {
  try {
    const theoremCount = await getTheoremCountCached();
    res.type('text/plain; charset=utf-8').send(String(theoremCount));
  } catch (e) {
    console.error('[count]', e);
    res.set('Cache-Control', 'no-store').status(503).type('text/plain').send('Count unavailable');
  }
});

/** Plain text, same as `request/lines`. */
app.get('/:userSegment/request/lines', ensureProjectUser, async (_req, res) => {
  try {
    const lineCount = await getLineCountCached();
    res.type('text/plain; charset=utf-8').send(String(lineCount));
  } catch (e) {
    console.error('[lines]', e);
    res.set('Cache-Control', 'no-store').status(503).type('text/plain').send('Lines unavailable');
  }
});

/** Same contract as `request/segment_detection` (POST `lean` → JSON `{lean}`). */
app.post('/:userSegment/request/segment_detection', ensureProjectUser, (req, res) => {
  const lean = req.body?.lean;
  if (typeof lean !== 'string') {
    res.status(400).json({ error: 'missing lean' });
    return;
  }
  try {
    const code = compile(lean + '\n');
    if (!(code instanceof LeanModule)) {
      res.status(500).json({ error: 'compile() root must be LeanModule' });
      return;
    }
    // Drop a leading caret so the module body starts at the first real token.
    if (code.args[0] instanceof LeanCaret) {
      code.args.shift();
    }
    // Stringify and trim trailing whitespace.
    const result = String(code).replace(/\s+$/, '');
    res.json({ lean: result });
  } catch (e) {
    console.error('[segment_detection]', e);
    res.json({ error: String(e?.message || e) });
  }
});

app.post('/:userSegment/request/hierarchy', ensureProjectUser, async (req, res) => {
  const { module, keyInput, includeExpandable } = req.body ?? {};
  if (typeof module !== 'string' || !module.trim() || !['callee', 'caller'].includes(keyInput)) {
    return res.status(400).json({ error: 'Expected module and keyInput (callee or caller)' });
  }
  try {
    const name = module.trim().replace(/\//g, '.');
    const lookup = includeExpandable === '1' || includeExpandable === 1
      ? hierarchyPreview : selectHierarchyFromDb;
    res.json(await lookup(name, keyInput === 'callee'));
  } catch (err) {
    console.error('[hierarchy]', err);
    res.status(500).json({ error: 'Hierarchy lookup failed' });
  }
});

/** String fingerprints for the LaTeX pictures of one module. */
app.post('/:userSegment/request/fingerprint', ensureProjectUser, (req, res) => {
  handleFingerprint(req, res).catch((e) => {
    console.error('[fingerprint]', e);
    res.status(500).json({ error: String(e?.message || e) });
  });
});

/** Replace `axiom.inverted` and `axiom.fingerprint` for one module after echo. */
app.post('/:userSegment/request/rebuild_fingerprint', ensureProjectUser, (req, res) => {
  handleRebuildFingerprint(req, res).catch((e) => {
    console.error('[rebuild_fingerprint]', e);
    res.status(500).json({ error: String(e?.message || e) });
  });
});

app.post('/:userSegment/request/conclusion', ensureProjectUser, async (req, res) => {
  const module = typeof req.body?.module === 'string' ? req.body.module.trim() : '';
  if (!module) return res.status(400).json({ error: 'missing module' });
  try {
    const latex = await fetchLemmaConclusionFromMysql(module);
    return res.json({ latex });
  } catch (error) {
    console.error('[lemma conclusion]', error);
    return res.status(500).json({ error: 'conclusion unavailable' });
  }
});

/** Same contract as `request/echo` (POST `module` → JSON `render` payload). */
app.post('/:userSegment/request/proof', ensureProjectUser, async (req, res) => {
  try {
    const module = String(req.body?.module || '').trim();
    if (!module) {
      res.status(400).json({ error: 'missing module' });
      return;
    }
    const abs = moduleToRepoLeanPath(module);
    if (!abs || !fileExists(abs)) {
      res.status(404).json({ error: 'not found', module });
      return;
    }
    const code = await loadLemmaVueCode(module, abs);
    const proofs = (code?.lemma || []).map((lemma) => lemma?.proof ?? null);
    res.json(proofs);
  } catch (e) {
    console.error('[lemma proof]', e);
    res.status(500).json({ error: String(e?.message || e) });
  }
});

app.post('/:userSegment/request/echo', ensureProjectUser, async (req, res) => {
  try {
    const {module} = req.body;
    if (!module || typeof module !== 'string') {
      res.status(400).json({ error: 'missing module' });
      return;
    }
    const abs = moduleToRepoLeanPath(module);
    if (!abs || !fileExists(abs)) {
      res.status(404).json({ error: 'not found', module });
      return;
    }
    const source = readLeanFile(abs);
    const code = await echo2vueFromSource(source, {
      module,
      leanAbsPath: abs,
    });
    // Proof fingerprints are the Echo `struct` trees. Write them here, with the
    // lemma row, and strip `struct` before the page sees the payload.
    const pool = getMysqlPool();
    if (pool) {
      const conn = await pool.getConnection();
      try {
        await replaceLemmaRow(conn, module, code, abs, Date.now());
      } finally {
        conn.release();
      }
    } else {
      stripEchoStructs(code.lemma);
    }
    code.user = PROJECT_USER;
    res.json(normalizeCodeMeta(code));
  } catch (e) {
    console.error('[lean echo]', e);
    res.status(500).json({ error: String(e?.message || e) });
  }
});

/** `ico/*.ico` (favicon etc.) now lives in `client/public/`; served under `/:userSegment/ico`. */
app.use('/:userSegment/ico', ensureProjectUser, express.static(path.join(REPO_ROOT, 'client', 'public'), {
  fallthrough: true,
  maxAge: STATIC_MAX_AGE,
}));

// Top-level `vue/` (single-file components) and its `../js/…` imports from the
// SFCs resolve to `client/js/` via the parallel `/:userSegment/js` mount.
app.use('/:userSegment/vue', ensureProjectUser, express.static(path.join(REPO_ROOT, 'vue'), {
  fallthrough: true,
  maxAge: STATIC_MAX_AGE,
}));
app.use('/:userSegment/dist', ensureProjectUser, express.static(path.join(REPO_ROOT, 'dist'), {
  fallthrough: true,
  // Content-hashed chunks can be cached forever; every stable-named entry
  // (pages.js, katex.js, assets/style.css, emitted fonts) must revalidate,
  // otherwise a fresh `npm run build:vue` is masked by the browser cache.
  setHeaders(res, filePath) {
    if (/[\\/]chunks[\\/]/.test(filePath)) {
      res.setHeader('Cache-Control', 'public, max-age=31536000, immutable');
    } else {
      res.setHeader('Cache-Control', 'no-cache');
    }
  },
}));
app.use('/:userSegment/js', ensureProjectUser, express.static(path.join(REPO_ROOT, 'client', 'js'), {
  fallthrough: true,
  // Hand-written modules have stable names (std.js, utility.js, …); always
  // revalidate so edits take effect without cache-busting query strings.
  setHeaders(res) {
    res.setHeader('Cache-Control', 'no-cache');
  },
}));

// Stylesheets (`css/*.css`) now live in `client/assets/`; still served under `/:userSegment/css`.
app.use('/:userSegment/css', ensureProjectUser, express.static(path.join(REPO_ROOT, 'client', 'assets'), {
  fallthrough: true,
  maxAge: STATIC_MAX_AGE,
}));

function renderPackageBrowserPage(res, module, userSegment) {
  const pkgDir = moduleToLemmaPackageDir(module);
  if (!pkgDir || !dirExists(pkgDir)) {
    res.status(404).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
      <p>No Lean file or package folder for module <code>${escapeHtml(module)}</code></p>`
    );
    return;
  }
  const { packages, theorems } = listLemmaPackageContents(pkgDir);
  const title = titleFromModule(module);
  const payloadJson = jsonForScriptEmbed({ packages, theorems });
  res.set('Content-Type', 'text/html; charset=utf-8');
  /** Avoid stale embedded JSON during dev (old process served string-only `theorems[]`). */
  if (process.env.NODE_ENV !== 'production') {
    res.set('Cache-Control', 'no-store');
  }
  res.render('package', { title, payloadJson, userSegment });
}

async function renderLemmaPage(res, module, userSegment) {
  module = stripDeclFolderPrefix(module);
  /**
   * A trailing dot (`Section.Name.`) browses the package folder.
   * `path.join` drops empty segments, so `Name.` must not map to `Name.lean`.
   */
  const modTrim = module.trim();
  if (modTrim.endsWith('.')) {
    const pkgMod = modTrim.replace(/\.+$/, '');
    if (!pkgMod) {
      res.status(404).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
        <p>Invalid <code>module</code> (only trailing dots).</p>`
      );
      return;
    }
    /** `moduleToLemmaPackageDir` is Lemma-relative: namespace `Nat` → `Lemma/Nat`. */
    const relPkgMod = stripDeclFolderPrefix(pkgMod);
    const pkgDir = moduleToLemmaPackageDir(relPkgMod);
    if (pkgDir && dirExists(pkgDir)) {
      renderPackageBrowserPage(res, relPkgMod, userSegment);
      return;
    }
    res.status(404).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
      <p>No package folder for <code>${escapeHtml(pkgMod)}</code></p>`
    );
    return;
  }

  const abs = moduleToRepoLeanPath(module);
  const leanMissing = !abs || !fileExists(abs);
  if (leanMissing) {
    const canonical = await resolveMissingModuleRedirect(module);
    if (canonical) {
      redirectToModule(res, userSegment, canonical);
      return;
    }
    /** A `Lemma/<module path>/` folder is the package browser. */
    const relPkgMod = stripDeclFolderPrefix(module);
    const pkgDir = moduleToLemmaPackageDir(relPkgMod);
    if (pkgDir && dirExists(pkgDir)) {
      renderPackageBrowserPage(res, relPkgMod, userSegment);
      return;
    }
    res.status(404).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
      <p>No Lean file for module <code>${escapeHtml(module)}</code></p>
      <p>Expected: <code>${escapeHtml(abs || '')}</code></p>`
    );
    return;
  }

  const cache = await refreshLemmaCacheIfStale(module, abs, { user: PROJECT_USER });
  const code = cache.code
    || (cache.stale
      ? renderSourceLemmaCode(module, abs, { proof: false })
      : await loadLemmaVueCode(module, abs, { proof: false }));
  renderLemmaCode(res, code, module, userSegment);
}

/** Render the page payload directly from the Lean source. */
function renderSourceLemmaCode(module, abs, { proof }) {
  const code = render2vueFromSource(readLeanFile(abs), { user: PROJECT_USER, proof });
  code.module = stripDeclFolderPrefix(module);
  return code;
}

/** Lemma payload for the page and for the deferred proof POST. */
async function loadLemmaVueCode(module, abs, { proof = true } = {}) {
  const echoAbs = leanEchoPath(abs);
  let code = null;
  let fromMysql = false;
  if (proof) {
    // Proof expansion: the `.echo.lean` sidecar decides whether MySQL or source is current.
    if (shouldLoadLemmaFromMysql(abs, echoAbs)) {
      try {
        const row = await fetchLemmaRowFromMysql(module, { proof });
        if (row) {
          code = codeFromMysqlRow(row, module, PROJECT_USER, { proof });
          if (code) {
            fromMysql = true;
            if (TERMINAL_ENABLED && !fileExists(echoAbs)) ensureEmptyEchoFile(echoAbs);
          }
        }
      } catch (e) {
        console.warn('[lean mysql]', e.message);
      }
    }
  } else {
    // Initial page payload: use the refreshed MySQL row regardless of `.echo.lean`
    // presence or mtime; never create the sidecar on this path.
    try {
      const row = await fetchLemmaRowFromMysql(module, { proof: false });
      if (row) {
        code = codeFromMysqlRow(row, module, PROJECT_USER, { proof: false });
        if (code) fromMysql = true;
      }
    } catch (e) {
      console.warn('[lean mysql]', e.message);
    }
  }
  if (proof && fromMysql && codeHasNoProof(code)) {
    // A lightweight refresh stores proofs as null; serve proofs from the source render.
    try {
      return renderSourceLemmaCode(module, abs, { proof: true });
    } catch (e) {
      console.warn('[lemma proof source fallback]', e?.message || e);
    }
  }
  if (!code) {
    code = renderSourceLemmaCode(module, abs, { proof });
  }
  return code;
}

function codeHasNoProof(code) {
  return (
    Array.isArray(code?.lemma) &&
    code.lemma.length > 0 &&
    code.lemma.every((lemma) => lemma && typeof lemma === 'object' && lemma.proof == null)
  );
}

/** First response omits proof text so given and imply can paint first. */
function withoutProof(code) {
  if (!Array.isArray(code.lemma)) return code;
  return {
    ...code,
    lemma: code.lemma.map((lemma) =>
      lemma && typeof lemma === 'object' ? { ...lemma, proof: null } : lemma
    ),
  };
}

function renderLemmaCode(res, code, module, userSegment) {
  const title = titleFromModule(module);
  const codeJson = jsonForScriptEmbed(normalizeCodeMeta(withoutProof(code)));
  res.set('Content-Type', 'text/html; charset=utf-8');
  res.render('lemma', { title, codeJson, userSegment });
}

/**
 * `?theorem=<abs path | repo path | dotted module>`: resolve any `.lean` file under the repo.
 * Dotted addresses are Lean namespaces (`Rat.DivMulS.eq.Div.of.Ne_0`): prefer `Lemma/`,
 * then `Theorem/`. An explicit folder prefix (`Theorem.…`, `Lemma.…`, `Def.…`) is used as written.
 * Symlinks are resolved and the real path must stay inside the repo.
 */
async function resolveTheoremPath(input) {
  const raw = String(input ?? '').trim();
  if (!raw) return null;
  const wslPath = process.platform === 'linux'
    ? /^\/{2,}(?:wsl\.localhost|wsl\$)\/[^/]+(\/.*)$/i.exec(raw.replace(/\\/g, '/'))
    : null;
  const cleaned = (wslPath?.[1] ?? raw).replace(/[\\/]+$/, '');
  if (!cleaned.endsWith('.lean')) {
    const absModule = moduleToRepoLeanPath(cleaned);
    if (absModule && fileExists(absModule)) return absModule;
    return null;
  }
  const candidate = path.isAbsolute(cleaned) ? cleaned : path.join(REPO_ROOT, cleaned);
  let abs;
  let root;
  try {
    [abs, root] = await Promise.all([fs.realpath(candidate), fs.realpath(REPO_ROOT)]);
  } catch {
    return null;
  }
  if (!abs.endsWith('.lean')) return null;
  const rel = path.relative(root, abs);
  if (!rel || rel.startsWith('..') || path.isAbsolute(rel)) return null;
  return abs;
}

/** Canonical `?theorem=` address for a file: the Lean namespace (no folder prefix). */
function theoremCanonicalModule(abs) {
  return leanFilePathToModule(abs);
}

async function renderTheoremPage(res, abs, userSegment) {
  const module = leanFilePathToModule(abs);
  if (!module) {
    res.status(404).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
      <p>Cannot derive a module name for <code>${escapeHtml(abs)}</code></p>`
    );
    return;
  }
  // Same initial-page path as `?lemma=` (`renderLemmaPage`): serve the refreshed
  // MySQL row with `proof: false`; proof expansion fetches proofs separately.
  const code = await loadLemmaVueCode(module, abs, { proof: false });
  renderLemmaCode(res, code, module, userSegment);
}

function escapeHtml(s) {
  return String(s)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

/**
 * Redirect to `?lemma=`; put `#suffix` in the URL fragment (not `%23` in the query value).
 * Put `#suffix` in the URL fragment when the module contains `#`.
 */
function redirectToModule(res, userSegment, module) {
  const seg = userSegment || PROJECT_USER;
  const hashIdx = module.indexOf('#');
  const base = hashIdx === -1 ? module : module.slice(0, hashIdx);
  const frag = hashIdx === -1 ? '' : `#${module.slice(hashIdx + 1)}`;
  const canonical = canonicalDeclParam(base);
  const query = canonical
    ? `${canonical.param}=${encodeURIComponent(canonical.value)}`
    : `module=${encodeURIComponent(base)}`;
  res.redirect(302, `/${seg}/?${query}${frag}`);
}

/** `Lemma.X` / `Theorem.X` → `{param:'lemma', value:'X'}`. Both folders share `?lemma=`. */
function canonicalDeclParam(module) {
  const match = /^(Lemma|Theorem)\.(.+)$/.exec(module);
  if (!match) return null;
  return { param: 'lemma', value: match[2] };
}

/** An existing capitalised repo directory (`Lemma`, `Def`, …). */
function isTopLevelFolder(head) {
  return /^[A-Z][A-Za-z0-9]*$/.test(head) && dirExists(path.join(REPO_ROOT, head));
}

/** `?lemma=Nat.Mul…` stays `Nat.Mul…`. Legacy `Lemma.` / `Theorem.` folder prefixes are stripped. */
function lemmaParamToModule(input) {
  let module = String(input ?? '').trim().replace(/\//g, '.');
  const hash = module.indexOf('#');
  if (hash !== -1) module = module.slice(0, hash);
  if (!module) return null;
  module = stripDeclFolderPrefix(module);
  return module || null;
}

/** `Lemma` or `Theorem` if `abs` lives in that repo folder, else null. */
function declFolderOfAbs(abs) {
  if (!abs) return null;
  const rel = path.relative(path.resolve(REPO_ROOT), path.resolve(abs));
  if (!rel || rel.startsWith('..') || path.isAbsolute(rel)) return null;
  const folder = rel.split(/[/\\]/)[0];
  return DECL_LIBRARY_FOLDERS.includes(folder) ? folder : null;
}

function declQueryParam(_folder) {
  return 'lemma';
}

app.use('/:userSegment/md', ensureProjectUser, (req, res, next) => {
  handleArxivMarkdown(req, res, next).catch((e) => {
    console.error('[arxiv md]', e);
    res.status(500).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Error</title><p>${escapeHtml(String(e?.message || e))}</p>`
    );
  });
});
app.use('/:userSegment/md', ensureProjectUser, (req, res, next) => {
  handleMdListing(req, res, next).catch((e) => {
    console.error('[md listing]', e);
    res.status(500).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Error</title><p>${escapeHtml(String(e?.message || e))}</p>`
    );
  });
});
app.use('/:userSegment/md', ensureProjectUser, express.static(path.join(REPO_ROOT, 'md'), {
  index: false,
  redirect: false,
  maxAge: STATIC_MAX_AGE,
}));
/** `website/png/*.png` now lives in `client/public/`; keep the `/website/png` URL stable. */
app.use('/:userSegment/website/png', ensureProjectUser, express.static(path.join(REPO_ROOT, 'client', 'public'), {
  fallthrough: true,
  maxAge: STATIC_MAX_AGE,
}));
app.use('/:userSegment/website', ensureProjectUser, 
  express.static(path.join(REPO_ROOT, 'website'), {
  index: false,
  redirect: false,
  maxAge: STATIC_MAX_AGE,
}));

/** Search page language from `?lang=` or `Accept-Language`. */
function searchPageLang(req) {
  const chosen = req?.query?.lang;
  if (typeof chosen === 'string' && chosen.trim() !== '') {
    const base = chosen.trim().toLowerCase().split(/[-_]/)[0];
    if (base === 'en' || base === 'zh' || base === 'fr') return base;
  }
  return homeLangFromAccept(req?.get?.('accept-language'));
}

async function renderSearchPage(res, dict, userSegment, req) {
  res.vary('Accept');
  try {
    const payload = await buildSearchPayload(dict, PROJECT_USER);
    rememberPage(dict, payload);
    if (process.env.NODE_ENV !== 'production') {
      res.set('Cache-Control', 'no-store');
    }
    const explicitJson = (req?.get('Accept') || '').split(',')
      .some((part) => /^\s*application\/json\s*(?:;|$)/i.test(part));
    if (payload.q != null && String(payload.q) !== '' && explicitJson &&
        req.accepts(['html', 'json']) === 'json') {
      return res.json(payload);
    }
    const lang = searchPageLang(req);
    let countScript = '';
    if (payload.q == null) {
      const landing = await homeLandingHtml(lang);
      payload.home = landing.home;
      payload.footer = landing.footer;
      countScript = landing.countScript;
    }
    const searchJson = jsonForScriptEmbed(payload);
    res.set('Content-Type', 'text/html; charset=utf-8');
    res.render('search', {
      lang,
      searchJson,
      userSegment,
      countScript,
      loadKatex: payload.q != null && String(payload.q) !== '',
    });
  } catch (err) {
    console.error('[search]', err);
    res.status(500).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
      <p>${escapeHtml(String(err?.message || err))}</p>`
    );
  }
}

function postFieldString(val) {
  if (val == null) return '';
  if (Array.isArray(val)) return String(val[val.length - 1] ?? '').trim();
  return String(val).trim();
}

/**
 * Lemma editor save (`render.vue` POST): write the existing file under `Lemma/` or `Theorem/`
 * (prefer Lemma, then Theorem), or create `Lemma/<module>.lean` when the file is new.
 * Assembles the file text in `assembleLemmaPost.js`.
 */
async function handleLemmaSavePost(res, userSegment, body) {
  let module = stripDeclFolderPrefix(postFieldString(body.module).replace(/\//g, '.'));
  if (!module || module.includes('..') || module.includes('\\')) {
    res.status(400).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Bad request</title><p>Invalid module.</p>`
    );
    return;
  }
  const leanPath = moduleToRepoLeanPath(module) || moduleToLeanPath(module);
  if (!leanPath) {
    res.status(400).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Bad request</title><p>Invalid module path.</p>`
    );
    return;
  }
  if (!declFolderOfAbs(leanPath)) {
    res.status(400).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Bad request</title><p>Module outside Lemma/ or Theorem/.</p>`
    );
    return;
  }

  let text;
  try {
    text = await assembleLeanSourceFromPostBody(body);
  } catch (err) {
    console.error('[lemma-save]', err);
    res.status(400).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Save failed</title>
      <p>${escapeHtml(String(err?.message || err))}</p>`
    );
    return;
  }

  await fs.mkdir(path.dirname(leanPath), { recursive: true });
  await fs.writeFile(leanPath, text, 'utf8');

  const folder = declFolderOfAbs(leanPath) || 'Lemma';
  res.redirect(302, `/${userSegment || PROJECT_USER}/?${declQueryParam(folder)}=${encodeURIComponent(module)}`);
}

/** Search form POST. Same handler as `/:userSegment/` POST. */
async function handleLeanPostSearch(req, res) {
  const userSegment = req.params.userSegment || PROJECT_USER;
  const body = req.body && typeof req.body === 'object' ? req.body : {};
  const moduleRaw = postFieldString(body.module);
  if (leanGetWantsSearch(body, moduleRaw)) {
    await renderSearchPage(res, body, userSegment, req);
    return;
  }
  const hasLemmaPayload =
    body.lemma != null && typeof body.lemma === 'object' && Object.keys(body.lemma).length > 0;
  if (moduleRaw && hasLemmaPayload) {
    if (!TERMINAL_ENABLED) return readOnlyResponse(res);
    await handleLemmaSavePost(res, userSegment, body);
    return;
  }
  res.redirect(302, `/${userSegment}/`);
}

async function renderHierarchyPage(res, query, keyInput, userSegment) {
  const v = query[keyInput];
  const moduleStr = typeof v === 'string' ? v.replace(/\//g, '.').trim() : '';
  if (!moduleStr) {
    res.status(400).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>hierarchy</title>
      <p>Missing <code>${escapeHtml(keyInput)}</code> module.</p>`
    );
    return;
  }
  let deep = false;
  if (query.deep !== undefined && query.deep !== null && String(query.deep) !== '') {
    const d = query.deep;
    if (typeof d === 'string') {
      try {
        deep = JSON.parse(d);
      } catch {
        deep = d === 'true' || d === '1';
      }
    } else {
      deep = Boolean(d);
    }
  }
  const invert = keyInput === 'callee';
  const graph = await establishHierarchyGraph(moduleStr, invert);
  const parent = [];
  detectCycleTraceback(graph, moduleStr, parent);
  const traceback = buildHierarchyTraceback(parent, moduleStr);
  const hierarchyJson = jsonForScriptEmbed({
    module: moduleStr,
    graph,
    traceback,
    keyInput,
    deep,
  });
  res.set('Content-Type', 'text/html; charset=utf-8');
  if (process.env.NODE_ENV !== 'production') {
    res.set('Cache-Control', 'no-store');
  }
  res.render('hierarchy', { hierarchyJson, userSegment });
}

/**
 * `?mathlib=name` → `mathlib.vue` with rows from the `mathlib` table.
 */
async function renderMathlibPage(res, name, userSegment, limit) {
  const lemma = await fetchMathlibLemmaPayloadsFromMysql(name, limit);
  const mathlibJson = jsonForScriptEmbed({ lemma });
  const title = name ? String(name) : 'mathlib';
  res.set('Content-Type', 'text/html; charset=utf-8');
  if (process.env.NODE_ENV !== 'production') {
    res.set('Cache-Control', 'no-store');
  }
  res.render('mathlib', { title, mathlibJson, userSegment });
}

/**
 * `?new=` edit shell for an existing `Lemma/<module>.lean` via `newTheorem.vue`.
 */
async function renderNewTheoremPage(res, module, userSegment) {
  const abs = moduleToLeanPath(module);
  let code;
  if (abs && fileExists(abs)) {
    const source = readLeanFile(abs);
    try {
      code = render2vueFromSource(source, { user: PROJECT_USER });
    } catch (err) {
      console.error('[new theorem]', err);
      res.status(500).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
        <p>${escapeHtml(String(err?.message || err))}</p>`
      );
      return;
    }
  } else {
    const row = await fetchMathlibRowByName(module);
    if (!row) {
      res.status(404).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
        <p>No Lean file for <code>${escapeHtml(module)}</code> and no matching <code>mathlib</code> row (exact <code>name</code>).</p>
        <p>Configure MySQL (<code>MYSQL_HOST</code>, …) and ensure a row exists, or add <code>Lemma/…</code>. Creating a lemma from an axiom row is not implemented here.</p>`
      );
      return;
    }
    try {
      code = buildNewTheoremCodeFromMathlibRow(row, module);
      code.user = PROJECT_USER;
    } catch (err) {
      console.error('[new theorem mathlib]', err);
      res.status(500).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
        <p>${escapeHtml(String(err?.message || err))}</p>`
      );
      return;
    }
  }
  if (!code.date || typeof code.date !== 'object') code.date = {};
  code.date.created = new Date().toISOString().slice(0, 10);
  delete code.date.updated;
  code.name = module;
  const newTheoremJson = jsonForScriptEmbed(normalizeCodeMeta(code));
  res.set('Content-Type', 'text/html; charset=utf-8');
  if (process.env.NODE_ENV !== 'production') {
    res.set('Cache-Control', 'no-store');
  }
  res.render('newTheorem', {
    title: module,
    newTheoremJson,
    userSegment,
  });
}

async function handleLeanGet(req, res) {
  const userSeg = req.params.userSegment || PROJECT_USER;

  /** `?theorem=` is retired. Resolve the file, then send it to `?lemma=<namespace>`. */
  if (req.query.theorem != null && String(req.query.theorem).trim() !== '') {
    try {
      const raw = String(req.query.theorem).trim();
      const abs = await resolveTheoremPath(raw);
      const canonical = abs && theoremCanonicalModule(abs);
      if (!canonical) {
        res.status(404).type('html').send(
          `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
          <p>Not a readable <code>.lean</code> file inside the repository:
          <code>${escapeHtml(raw)}</code></p>`
        );
        return;
      }
      res.redirect(302, `/${userSeg}/?lemma=${encodeURIComponent(canonical)}`);
    } catch (err) {
      console.error('[theorem]', err);
      res.status(500).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
        <p>${escapeHtml(String(err?.message || err))}</p>`
      );
    }
    return;
  }

  /** `?lemma=<namespace>` — where `?lemma=Lemma.…` redirects to. */
  if (req.query.lemma != null && String(req.query.lemma).trim() !== '') {
    try {
      let raw = String(req.query.lemma).trim();
      // Remote file links sometimes prefix an absolute repo path with the host name
      // (`ubuntu-22.04:/home/…/Foo.lean`). Drop the `<host>:` prefix and redirect to the
      // plain absolute path, preserving any other query parameters.
      const hostPrefix = raw.match(/^[^/\s]+:(\/.*)$/);
      if (hostPrefix) {
        const params = new URLSearchParams(req.query);
        params.set('lemma', hostPrefix[1]);
        res.redirect(302, `${req.path}?${params.toString()}`);
        return;
      }
      if (raw.endsWith('.lean')) {
        const abs = await resolveTheoremPath(raw);
        const module = abs && leanFilePathToModule(abs);
        const folder = abs && declFolderOfAbs(abs);
        if (!module || !folder || !fileExists(abs) || !(await fs.stat(abs)).isFile()) {
          res.status(404).type('html').send(
            `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
            <p>Not a readable <code>.lean</code> file under <code>Lemma/</code> or <code>Theorem/</code>:
            <code>${escapeHtml(raw)}</code></p>`
          );
          return;
        }
        res.redirect(302, `/${userSeg}/?lemma=${encodeURIComponent(module)}`);
        return;
      }
      const module = lemmaParamToModule(raw);
      if (!module) {
        res.status(404).type('html').send(
          `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
          <p>Not a module: <code>${escapeHtml(String(req.query.lemma))}</code></p>`
        );
        return;
      }
      const rawMod = String(raw).trim().replace(/\//g, '.');
      // `Theorem.Rat.Foo` → `?lemma=Rat.Foo`. A trailing dot is a folder page (`Nat.`)
      // and is compared as written, so it is not rewritten into a file address.
      if (rawMod !== module) {
        res.redirect(302, `/${userSeg}/?lemma=${encodeURIComponent(module)}`);
        return;
      }
      await renderLemmaPage(res, module, userSeg);
    } catch (err) {
      console.error('[lemma]', err);
      res.status(500).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
        <p>${escapeHtml(String(err?.message || err))}</p>`
      );
    }
    return;
  }

  const raw = req.query.module;
  if (leanGetWantsSearch(req.query, raw)) {
    await renderSearchPage(res, req.query, userSeg, req);
    return;
  }

  const newRaw = req.query.new;
  if (newRaw != null && String(newRaw).trim() !== '') {
    const modNew = String(newRaw).trim().replace(/\//g, '.');
    try {
      await renderNewTheoremPage(res, modNew, userSeg);
    } catch (err) {
      console.error('[new]', err);
      res.status(500).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
        <p>${escapeHtml(String(err?.message || err))}</p>`
      );
    }
    return;
  }

  const calleeRaw = req.query.callee;
  if (calleeRaw != null && String(calleeRaw).trim() !== '') {
    try {
      await renderHierarchyPage(res, req.query, 'callee', userSeg);
    } catch (err) {
      console.error('[hierarchy callee]', err);
      res.status(500).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
        <p>${escapeHtml(String(err?.message || err))}</p>`
      );
    }
    return;
  }
  const callerRaw = req.query.caller;
  if (callerRaw != null && String(callerRaw).trim() !== '') {
    try {
      await renderHierarchyPage(res, req.query, 'caller', userSeg);
    } catch (err) {
      console.error('[hierarchy caller]', err);
      res.status(500).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
        <p>${escapeHtml(String(err?.message || err))}</p>`
      );
    }
    return;
  }

  /** `?mathlib=div_zero` (the key may be present with an empty value). */
  if (Object.prototype.hasOwnProperty.call(req.query, 'mathlib')) {
    const name = req.query.mathlib == null ? '' : String(req.query.mathlib).trim();
    const limRaw = req.query.limit;
    const limit =
      limRaw != null && String(limRaw).trim() !== '' ? Number(limRaw) : 100;
    try {
      await renderMathlibPage(res, name, userSeg, limit);
    } catch (err) {
      console.error('[mathlib]', err);
      res.status(500).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
        <p>${escapeHtml(String(err?.message || err))}</p>`
      );
    }
    return;
  }

  if (raw === undefined || raw === null || raw === '') {
    await renderSearchPage(res, { q: '' }, userSeg, req);
    return;
  }
  if (typeof raw !== 'string') {
    res.status(400).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>lemma</title>
      <p><code>module</code> must be a string.</p>`
    );
    return;
  }
  let module = raw.trim();
  if (!module) {
    await renderSearchPage(res, { q: '' }, userSeg, req);
    return;
  }
  /** Absolute or Lemma-relative `.lean` path → dotted module + redirect. */
  if (module.endsWith('.lean')) {
    const canonical = leanPathToModule(module);
    if (!canonical) {
      res.status(400).type('html').send(
        `<!DOCTYPE html><meta charset="utf-8"><title>lemma</title>
      <p>Could not resolve this <code>.lean</code> path to a module under <code>Lemma/</code>
      (must lie under this repo’s <code>Lemma</code> tree).</p>`
      );
      return;
    }
    redirectToModule(res, req.params.userSegment || PROJECT_USER, canonical);
    return;
  }
  module = module.replace(/\//g, '.');
  const hashInQuery = module.indexOf('#');
  if (hashInQuery !== -1) {
    module = module.slice(0, hashInQuery);
  }
  /** `?module=Lemma.…` / `?module=Theorem.…` → `?lemma=…`. */
  const canonical = canonicalDeclParam(module);
  if (canonical) {
    res.redirect(302, `/${userSeg}/?${canonical.param}=${encodeURIComponent(canonical.value)}`);
    return;
  }
  /**
   * Legacy `?lemma=<Lemma-relative module>`: without a top-level prefix the module
   * resolves under `Lemma/`, so it is a lemma address — canonicalise it to `?lemma=`
   * e.g. `?lemma=Matrix.Grad_Softmax.…` → `?lemma=Matrix.Grad_Softmax.…`.
   */
  if (!isTopLevelFolder(module.split('.')[0])) {
    res.redirect(302, `/${userSeg}/?lemma=${encodeURIComponent(module)}`);
    return;
  }
  renderLemmaPage(res, module, userSeg).catch((err) => {
    console.error('[lean]', err);
    res.status(500).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
      <p>${escapeHtml(err.message)}</p>`
    );
  });
}

app.get('/:userSegment', ensureProjectUser, handleLeanGet);
app.get('/:userSegment/', ensureProjectUser, handleLeanGet);
/** Search form POST. */
function handleLeanPostSearchRoute(req, res) {
  handleLeanPostSearch(req, res).catch((err) => {
    console.error('[lean post]', err);
    res.status(500).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Server error</title>
      <p>${escapeHtml(String(err?.message || err))}</p>`
    );
  });
}

app.post('/:userSegment', ensureProjectUser, handleLeanPostSearchRoute);
app.post('/:userSegment/', ensureProjectUser, handleLeanPostSearchRoute);

app.get('/', (req, res) => {
  const q = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
  res.redirect(302, `/${PROJECT_USER}/${q}`);
});

const server = app.listen(PORT, '0.0.0.0', () => {
  const origin =
    PORT === 80 ? 'http://127.0.0.1' : `http://127.0.0.1:${PORT}`;
  console.log(`Lemma server  ${origin}/${PROJECT_USER}/`);
  console.log(`  static:      /${PROJECT_USER}/static/`);
  console.log(`  compiler:    JS (render2vue.js)`);
  if (getMysqlConfig()) {
    console.log('  mysql:       lemma from DB when a .echo.lean file exists');
  }
  getRepoStatsCached().catch((e) =>
    console.warn('[repo-stats warm]', e?.message || e)
  );
});

/* ---- Integrated terminal: real PTY streamed over WebSocket ----
   One connection == one persistent interactive shell running inside a PTY
   (see server/terminalPty.js). Lets ncurses apps like `htop` render live. */
const termWss = new WebSocketServer({ noServer: true });
server.on('upgrade', (req, socket, head) => {
  let pathname = '/';
  try { pathname = new URL(req.url, 'http://localhost').pathname; } catch { /* malformed */ }
  // Match /:userSegment/api/terminal/ws (same prefix as the HTTP terminal routes).
  const parts = pathname.split('/').filter(Boolean);
  const isTerminal = parts.length === 4 && parts[1] === 'api' && parts[2] === 'terminal' && parts[3] === 'ws';
  if (!isTerminal || parts[0] !== PROJECT_USER) { socket.destroy(); return; }
  if (!TERMINAL_ENABLED) {
    const reason = 'Terminal disabled';
    try {
      socket.write(`HTTP/1.1 403 ${reason}\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: ${Buffer.byteLength(reason)}\r\n\r\n${reason}`);
    } catch { /* socket already closed */ }
    socket.destroy();
    return;
  }
  termWss.handleUpgrade(req, socket, head, (ws) => termWss.emit('connection', ws, req));
});
termWss.on('connection', (ws, req) => attachTerminalPty(ws, req));
