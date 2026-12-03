/**
 * Lean lemma browser — pure Node.js (reads `.lean` files, JS compiler, EJS shell).
 * Optional MySQL cache: when a `.echo.lean` file exists, load the lemma row from MySQL.
 */
import express from 'express';
import path from 'path';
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
} from './lean/modulePath.mjs';
import { echo2vueFromSource, render2vueFromSource } from './lean/index.mjs';
import { compile, LeanModule, LeanCaret } from '../server/parser/lean.mjs';
import { jsonForScriptEmbed } from './lean/jsonForScriptEmbed.mjs';
import { listLemmaTopLevelDirs } from './lean/lemmaSections.mjs';
import { handleExecute } from './lean/execute.mjs';
import { handleUnicodeLatex } from './lean/unicodeLatex.mjs';
import { handleDisambiguate } from './lean/disambiguate.mjs';
import { handleRecent } from './lean/recent.mjs';
import {
  leanEchoPath,
  getMysqlConfig,
  shouldLoadLemmaFromMysql,
  fetchLemmaRowFromMysql,
  fetchMathlibLemmaPayloadsFromMysql,
  fetchMathlibRowByName,
  codeFromMysqlRow,
  ensureEmptyEchoFile,
  getMysqlPool,
} from './lean/fetchLemmaMysql.mjs';
import { replaceLemmaRow, stripEchoStructs } from './lean/replaceLemmaRow.mjs';
import { buildNewTheoremCodeFromMathlibRow } from './lean/newTheoremBootstrap.mjs';
import { assembleLeanSourceFromPostBody } from './lean/assembleLemmaPost.mjs';
import { handleDeleteLemma } from './lean/deleteLemma.mjs';
import { handleDeletePackage } from './lean/deletePackage.mjs';
import { handleRenameLemma } from './lean/renameLemma.mjs';
import { handleRebuildFingerprint } from './lean/rebuildFingerprint.mjs';
import { handleFingerprint } from './lean/fingerprintLookup.mjs';
import { buildSearchPayload, leanGetWantsSearch } from './lean/buildSearchPayload.mjs';
import {
  resolveMissingModuleRedirect,
  resolveUnderscoreModuleAlias,
} from './lean/moduleResolve.mjs';
import {
  establishHierarchyGraph,
  detectCycleTraceback,
  buildHierarchyTraceback,
} from './lean/hierarchyData.mjs';
import { renderWebsiteIndex, handleWebsiteMd, handleArxivMarkdown, handleMdListing, homeLandingHtml, homeLangFromAccept } from './lean/website.mjs';
import { handleMathlibRequest } from './lean/mathlibRequest.mjs';
import { getRepoStatsCached } from './lean/lemmaRepoStats.mjs';
import {
  searchLeanFilesRecursiveUnderFolder,
  FOLDER_LEAN_SEARCH_MAX_HITS,
} from './lean/folderLeanSearch.mjs';
import { getGitStatus, getGitDiff, stageFile, unstageFile, stageAll, unstageAll, discardFile, discardAll, commit, push, writeFileContent, listDirFiles, listExplorerDir, pathsExist, readFileContent, getGitBlame, getTerminalInfo, runTerminalCommand, getVscodeSettings, saveVscodeSettings, getTerminalHistory, saveTerminalHistory, searchRepoContent, replaceRepoContent, ensureCommitMsgTemplate, listRepoFiles, findLeanModule } from './vscode.mjs';
import wsPkg from 'ws';
// ws < 8 exposes the server class as `.Server`; ws >= 8 also aliases it as
// `.WebSocketServer`. Support both so the named import works across versions.
const WebSocketServer = wsPkg.WebSocketServer || wsPkg.Server;
import { attachTerminalPty } from './terminalPty.mjs';

const VIEWS = path.join(REPO_ROOT, 'server', 'views');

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

app.use(express.urlencoded({ extended: true, limit: '50mb' }));
app.use(express.json({ limit: '2mb' }));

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

// katex is installed from npm (node_modules/katex). Serve that package only —
// not the rest of node_modules — and keep pages that still request the vendored
// unpkg path (`/unpkg.com/katex@0.16.21/…` and `…/static/unpkg.com/katex@0.16.21/…`).
const KATEX_PKG = path.join(REPO_ROOT, 'node_modules', 'katex');
const katexFiles = express.static(KATEX_PKG, {
  index: false,
  fallthrough: false,
  maxAge: STATIC_MAX_AGE,
});
app.use('/node_modules/katex', katexFiles);
app.use('/lean/node_modules/katex', katexFiles);
app.use((req, res, next) => {
  const marker = '/unpkg.com/katex@0.16.21/';
  const at = req.path.indexOf(marker);
  if (at < 0) return next();
  const rel = req.path.slice(at + marker.length);
  if (!rel || rel.includes('..')) return res.status(400).end();
  const q = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
  req.url = '/' + rel + q;
  return katexFiles(req, res, next);
});

// axios is installed from npm (node_modules/axios). Same as katex: this package only,
// and leftover `/unpkg.com/axios@0.24.0/` requests (including under /static/) still resolve.
const AXIOS_PKG = path.join(REPO_ROOT, 'node_modules', 'axios');
const axiosFiles = express.static(AXIOS_PKG, {
  index: false,
  fallthrough: false,
  maxAge: STATIC_MAX_AGE,
});
app.use('/node_modules/axios', axiosFiles);
app.use('/lean/node_modules/axios', axiosFiles);
app.use((req, res, next) => {
  const marker = '/unpkg.com/axios@0.24.0/';
  const at = req.path.indexOf(marker);
  if (at < 0) return next();
  const rel = req.path.slice(at + marker.length);
  if (!rel || rel.includes('..')) return res.status(400).end();
  const q = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
  req.url = '/' + rel + q;
  return axiosFiles(req, res, next);
});

// clipboard is installed from npm (node_modules/clipboard). This package only;
// leftover `/unpkg.com/clipboard@2.0.11/` requests still resolve.
const CLIPBOARD_PKG = path.join(REPO_ROOT, 'node_modules', 'clipboard');
const clipboardFiles = express.static(CLIPBOARD_PKG, {
  index: false,
  fallthrough: false,
  maxAge: STATIC_MAX_AGE,
});
app.use('/node_modules/clipboard', clipboardFiles);
app.use('/lean/node_modules/clipboard', clipboardFiles);
app.use((req, res, next) => {
  const marker = '/unpkg.com/clipboard@2.0.11/';
  const at = req.path.indexOf(marker);
  if (at < 0) return next();
  const rel = req.path.slice(at + marker.length);
  if (!rel || rel.includes('..')) return res.status(400).end();
  const q = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
  req.url = '/' + rel + q;
  return clipboardFiles(req, res, next);
});

// file-saver is installed from npm (node_modules/file-saver). This package only;
// leftover `/unpkg.com/file-saver@2.0.5/` requests still resolve.
const FILE_SAVER_PKG = path.join(REPO_ROOT, 'node_modules', 'file-saver');
const fileSaverFiles = express.static(FILE_SAVER_PKG, {
  index: false,
  fallthrough: false,
  maxAge: STATIC_MAX_AGE,
});
app.use('/node_modules/file-saver', fileSaverFiles);
app.use('/lean/node_modules/file-saver', fileSaverFiles);
app.use((req, res, next) => {
  const marker = '/unpkg.com/file-saver@2.0.5/';
  const at = req.path.indexOf(marker);
  if (at < 0) return next();
  const rel = req.path.slice(at + marker.length);
  if (!rel || rel.includes('..')) return res.status(400).end();
  const q = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
  req.url = '/' + rel + q;
  return fileSaverFiles(req, res, next);
});

// qs, vue, lz-string, prismjs, highlight.js, marked: npm packages only.
// Relative page URLs are requested under /lean/node_modules/… as well as /node_modules/….
function mountNpmPkg(name, unpkgMarker) {
  const pkgDir = path.join(REPO_ROOT, 'node_modules', name);
  const files = express.static(pkgDir, {
    index: false,
    fallthrough: false,
    maxAge: STATIC_MAX_AGE,
  });
  app.use('/node_modules/' + name, files);
  app.use('/lean/node_modules/' + name, files);
  app.use((req, res, next) => {
    const at = req.path.indexOf(unpkgMarker);
    if (at < 0) return next();
    const rel = req.path.slice(at + unpkgMarker.length);
    if (!rel || rel.includes('..')) return res.status(400).end();
    const q = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
    req.url = '/' + rel + q;
    return files(req, res, next);
  });
}
mountNpmPkg('qs', '/unpkg.com/qs@6.10.2/');
mountNpmPkg('vue', '/unpkg.com/vue@3.5.13/');
mountNpmPkg('lz-string', '/unpkg.com/lz-string@1.5.0/');
mountNpmPkg('prismjs', '/unpkg.com/prismjs@1.30.0/');
mountNpmPkg('highlight.js', '/unpkg.com/highlight.js/8.8.0/');
mountNpmPkg('marked', '/unpkg.com/marked@2.1.3/');

// CodeMirror 6 packages are served from node_modules/@codemirror/*, @lezer/*, and style-mod
const CM6_SCOPES = ['@codemirror', '@lezer', '@marijn'];
for (const scope of CM6_SCOPES) {
  const pkgPath = path.join(REPO_ROOT, 'node_modules', scope);
  const files = express.static(pkgPath, {
    index: false,
    fallthrough: false,
    maxAge: STATIC_MAX_AGE,
  });
  app.use(`/node_modules/${scope}`, files);
  app.use(`/lean/node_modules/${scope}`, files);
}
// style-mod is a flat package (no scope)
for (const pkg of ['style-mod', 'crelt', 'w3c-keyname']) {
  const pkgPath = path.join(REPO_ROOT, 'node_modules', pkg);
  const files = express.static(pkgPath, {
    index: false,
    fallthrough: false,
    maxAge: STATIC_MAX_AGE,
  });
  app.use(`/node_modules/${pkg}`, files);
  app.use(`/lean/node_modules/${pkg}`, files);
}

app.get(['/py', '/py/'], (req, res) => res.redirect(302, `http://localhost:8080${req.originalUrl}`));

/** Serve real CM6 / Lezer package ESM from node_modules (import map → /__cm__/*). */
function resolveCmEsmEntrySync(pkg) {
  if (!pkg || pkg.includes('..') || pkg.startsWith('/') || pkg.includes('\\')) return null;
  // Scoped (@scope/name) or flat (name) only — matches server/views/codemirror-importmap.ejs
  if (!/^(@[\w.-]+\/[\w.-]+|[\w.-]+)$/.test(pkg)) return null;
  return path.join(REPO_ROOT, 'node_modules', pkg, 'package.json');
}

async function resolveCmEsmFile(pkg) {
  const pkgJsonPath = resolveCmEsmEntrySync(pkg);
  if (!pkgJsonPath) return null;
  let pkgJson;
  try {
    pkgJson = JSON.parse(await fs.readFile(pkgJsonPath, 'utf8'));
  } catch {
    return null;
  }
  let entry = pkgJson.exports;
  if (entry && typeof entry === 'object') {
    if (entry['.']) entry = entry['.'];
    if (typeof entry === 'object') entry = entry.import || entry.default || entry;
    if (typeof entry === 'object') entry = entry.default || entry.import;
  }
  if (typeof entry !== 'string') entry = pkgJson.module || pkgJson.main;
  if (typeof entry !== 'string') return null;
  const pkgDir = path.dirname(pkgJsonPath);
  const file = path.resolve(pkgDir, entry);
  if (!file.startsWith(pkgDir + path.sep)) return null;
  try {
    await fs.access(file);
  } catch {
    return null;
  }
  return file;
}

app.get('/:userSegment/__cm__/*pkg', async (req, res) => {
  try {
    const pkg = Array.isArray(req.params.pkg) ? req.params.pkg.join('/') : req.params.pkg;
    const file = await resolveCmEsmFile(pkg);
    if (!file) {
      res.status(404).type('text').send(`// unknown package: ${pkg}`);
      return;
    }
    const src = await fs.readFile(file, 'utf8');
    res.set('Content-Type', 'text/javascript; charset=utf-8');
    res.set(
      'Cache-Control',
      process.env.NODE_ENV === 'production' ? 'public, max-age=3600' : 'no-store',
    );
    res.send(src);
  } catch (e) {
    console.error('[__cm__]', e);
    res.status(500).type('text').send(`// error: ${e.message}`);
  }
});

/** Lemma tree size for `website` home.md `<label id=count>` / `<label id=lines>`. */
app.get('/:userSegment/api/repo-stats.json', ensureProjectUser, async (_req, res) => {
  try {
    const { theoremCount, lineCount } = await getRepoStatsCached();
    res.set('Cache-Control', 'public, max-age=300');
    res.json({ theoremCount, lineCount });
  } catch (e) {
    console.error('[repo-stats]', e);
    res.status(500).json({ error: String(e?.message || e) });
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

/** Batch existence check for open editor tabs (deleted files get struck through). */
app.post('/:userSegment/api/exists.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await pathsExist(req.body?.paths));
  } catch (e) {
    console.error('[exists]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/* ---- Web UI settings (.vscode/frontend.json, gitignored) ---- */
app.get('/:userSegment/api/settings.json', ensureProjectUser, async (_req, res) => {
  res.json(await getVscodeSettings());
});
app.post('/:userSegment/api/settings', ensureProjectUser, async (req, res) => {
  try {
    res.json(await saveVscodeSettings(req.body));
  } catch (e) {
    console.error('[settings]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/* ---- Web UI terminal history (.vscode/terminal-history.json, gitignored) ---- */
app.get('/:userSegment/api/terminal/history.json', ensureProjectUser, async (_req, res) => {
  res.json(await getTerminalHistory());
});
app.post('/:userSegment/api/terminal/history', ensureProjectUser, async (req, res) => {
  try {
    res.json(await saveTerminalHistory(req.body?.history));
  } catch (e) {
    console.error('[terminal-history]', e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

/* ---- Integrated terminal (bottom panel, Ctrl+J) ---- */
app.get('/:userSegment/api/terminal/info.json', ensureProjectUser, (_req, res) => {
  res.json(getTerminalInfo());
});
app.post('/:userSegment/api/terminal/exec', ensureProjectUser, async (req, res) => {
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

/** Read a worktree file — single-editor view for files with no git changes. */
app.get('/:userSegment/api/git/file.json', ensureProjectUser, async (req, res) => {
  try {
    res.json(await readFileContent(String(req.query.path ?? '')));
  } catch (e) {
    console.error('[git file]', e);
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
    const { theoremCount } = await getRepoStatsCached();
    res.type('text/plain; charset=utf-8').send(String(theoremCount));
  } catch (e) {
    console.error('[count]', e);
    res.status(500).type('text/plain').send('0');
  }
});

/** Plain text, same as `request/lines`. */
app.get('/:userSegment/request/lines', ensureProjectUser, async (_req, res) => {
  try {
    const { lineCount } = await getRepoStatsCached();
    res.type('text/plain; charset=utf-8').send(String(lineCount));
  } catch (e) {
    console.error('[lines]', e);
    res.status(500).type('text/plain').send('0');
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
  maxAge: STATIC_MAX_AGE,
  // Stable-named entry files (pages.js, assets/style.css) must revalidate, otherwise
  // a fresh `npm run build:vue` is masked by the browser cache until a hard reload.
  // Hashed chunks (chunks/*-<hash>.js) keep the long cache since their name changes per build.
  setHeaders(res, filePath) {
    if (/[\\/]pages\.js$/.test(filePath) || /[\\/]assets[\\/][^\\/]+\.css$/.test(filePath)) {
      res.setHeader('Cache-Control', 'no-cache');
    }
  },
}));
app.use('/:userSegment/js', ensureProjectUser, express.static(path.join(REPO_ROOT, 'client', 'js'), {
  fallthrough: true,
  maxAge: STATIC_MAX_AGE,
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
    /** A `Lemma/<module path>/` folder is the package browser. */
    const relPkgMod = stripDeclFolderPrefix(module);
    const pkgDir = moduleToLemmaPackageDir(relPkgMod);
    if (pkgDir && dirExists(pkgDir)) {
      renderPackageBrowserPage(res, relPkgMod, userSegment);
      return;
    }
    const underscored = resolveUnderscoreModuleAlias(module);
    if (underscored) {
      redirectToModule(res, userSegment, underscored);
      return;
    }
    const canonical = resolveMissingModuleRedirect(module);
    if (canonical) {
      redirectToModule(res, userSegment, canonical);
      return;
    }
    res.status(404).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
      <p>No Lean file for module <code>${escapeHtml(module)}</code></p>
      <p>Expected: <code>${escapeHtml(abs || '')}</code></p>`
    );
    return;
  }

  const code = await loadLemmaVueCode(module, abs);
  renderLemmaCode(res, code, module, userSegment);
}

/** Lemma payload for the page and for the deferred proof POST. */
async function loadLemmaVueCode(module, abs) {
  const echoAbs = leanEchoPath(abs);
  let code = null;
  if (shouldLoadLemmaFromMysql(abs, echoAbs)) {
    try {
      const row = await fetchLemmaRowFromMysql(module);
      if (row) {
        code = codeFromMysqlRow(row, module, PROJECT_USER);
        if (code && !fileExists(echoAbs)) ensureEmptyEchoFile(echoAbs);
      }
    } catch (e) {
      console.warn('[lean mysql]', e.message);
    }
  }
  if (!code) {
    code = render2vueFromSource(readLeanFile(abs), { user: PROJECT_USER });
    code.module = stripDeclFolderPrefix(module);
  }
  return code;
}

/** First response omits proof text so given and imply can paint first. */
function withoutProof(code) {
  const shell = JSON.parse(JSON.stringify(code));
  for (const lemma of shell.lemma || []) lemma.proof = null;
  return shell;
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
  const cleaned = raw.replace(/[\\/]+$/, '');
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
  // Same cache logic as `?lemma=` (`renderLemmaPage`): serve the MySQL row while the
  // echo file is stale/missing, otherwise parse-only; the client's echo POST fills proof LaTeX.
  const echoAbs = leanEchoPath(abs);
  let code = null;
  if (shouldLoadLemmaFromMysql(abs, echoAbs)) {
    try {
      const row = await fetchLemmaRowFromMysql(module);
      if (row) {
        code = codeFromMysqlRow(row, module, PROJECT_USER);
        if (code && !fileExists(echoAbs)) ensureEmptyEchoFile(echoAbs);
      }
    } catch (e) {
      console.warn('[lean mysql]', e.message);
    }
  }
  if (!code) {
    code = render2vueFromSource(readLeanFile(abs), { user: PROJECT_USER });
    code.module = stripDeclFolderPrefix(module);
  }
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

/** `Lemma.X` → `{param:'lemma', value:'X'}`, `Theorem.X` → `{param:'theorem', value:'X'}`. */
function canonicalDeclParam(module) {
  const match = /^(Lemma|Theorem)\.(.+)$/.exec(module);
  if (!match) return null;
  return { param: match[1] === 'Lemma' ? 'lemma' : 'theorem', value: match[2] };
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

function declQueryParam(folder) {
  return folder === 'Theorem' ? 'theorem' : 'lemma';
}

/** No trailing-slash redirect: some proxies strip `/` and would loop with `→ /:userSegment/website/`. */
app.get(['/:userSegment/website', '/:userSegment/website/'], ensureProjectUser, renderWebsiteIndex);
app.use('/:userSegment/website/md', ensureProjectUser, (req, res) => {
  if (req.method !== 'GET') {
    res.status(405).type('text/plain').send('Method not allowed');
    return;
  }
  handleWebsiteMd(req, res).catch((e) => {
    console.error('[website md]', e);
    res.status(500).type('html').send(
      `<!DOCTYPE html><meta charset="utf-8"><title>Error</title><p>${escapeHtml(String(e?.message || e))}</p>`
    );
  });
});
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
  try {
    const payload = await buildSearchPayload(dict, PROJECT_USER);
    let countScript = '';
    if (payload.q == null) {
      const landing = await homeLandingHtml(searchPageLang(req));
      payload.home = landing.home;
      payload.footer = landing.footer;
      countScript = landing.countScript;
    }
    const searchJson = jsonForScriptEmbed(payload);
    res.set('Content-Type', 'text/html; charset=utf-8');
    if (process.env.NODE_ENV !== 'production') {
      res.set('Cache-Control', 'no-store');
    }
    res.render('search', {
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
 * Assembles the file text in `assembleLemmaPost.mjs`.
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

  /** `?theorem=<path | module>` — render any repo `.lean` file, not only `Lemma/`. */
  if (req.query.theorem != null && String(req.query.theorem).trim() !== '') {
    try {
      const raw = String(req.query.theorem).trim();
      const abs = await resolveTheoremPath(raw);
      if (!abs) {
        res.status(404).type('html').send(
          `<!DOCTYPE html><meta charset="utf-8"><title>Not found</title>
          <p>Not a readable <code>.lean</code> file inside the repository:
          <code>${escapeHtml(raw)}</code></p>`
        );
        return;
      }
      // Canonicalise to the Lean namespace and the folder the file actually lives in
      // (`…/Theorem/Rat/…/Ne_0.lean` → `?theorem=Rat.…Ne_0`; a Lemma file → `?lemma=`).
      const canonical = theoremCanonicalModule(abs);
      const folder = declFolderOfAbs(abs);
      if (canonical) {
        const param = declQueryParam(folder || 'Theorem');
        const rawMod = raw.replace(/[\\/]+$/, '').endsWith('.lean')
          ? ''
          : stripDeclFolderPrefix(String(raw).trim().replace(/\//g, '.'));
        if (rawMod !== canonical || param !== 'theorem') {
          res.redirect(302, `/${userSeg}/?${param}=${encodeURIComponent(canonical)}`);
          return;
        }
      }
      await renderTheoremPage(res, abs, userSeg);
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
        res.redirect(302, `/${userSeg}/?${declQueryParam(folder)}=${encodeURIComponent(module)}`);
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
      const abs = moduleToRepoLeanPath(module);
      const folder = abs && declFolderOfAbs(abs);
      const param = folder === 'Theorem' ? 'theorem' : 'lemma';
      const rawMod = String(raw).trim().replace(/\//g, '.');
      if (param === 'theorem' || rawMod !== module) {
        res.redirect(302, `/${userSeg}/?${param}=${encodeURIComponent(module)}`);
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
    await renderSearchPage(res, { q: '', mode: 'lean' }, userSeg, req);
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
    await renderSearchPage(res, { q: '', mode: 'lean' }, userSeg, req);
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
  /** `?lemma=Lemma.…` → `?lemma=…`, `?lemma=Theorem.…` → `?theorem=…`. */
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
  console.log(`  compiler:    JS (render2vue.mjs)`);
  if (getMysqlConfig()) {
    console.log('  mysql:       lemma from DB when a .echo.lean file exists');
  }
  getRepoStatsCached().catch((e) =>
    console.warn('[repo-stats warm]', e?.message || e)
  );
});

/* ---- Integrated terminal: real PTY streamed over WebSocket ----
   One connection == one persistent interactive shell running inside a PTY
   (see server/terminalPty.mjs). Lets ncurses apps like `htop` render live. */
const termWss = new WebSocketServer({ noServer: true });
server.on('upgrade', (req, socket, head) => {
  let pathname = '/';
  try { pathname = new URL(req.url, 'http://localhost').pathname; } catch { /* malformed */ }
  // Match /:userSegment/api/terminal/ws (same prefix as the HTTP terminal routes).
  const parts = pathname.split('/').filter(Boolean);
  const isTerminal = parts.length === 4 && parts[1] === 'api' && parts[2] === 'terminal' && parts[3] === 'ws';
  if (!isTerminal || parts[0] !== PROJECT_USER) { socket.destroy(); return; }
  termWss.handleUpgrade(req, socket, head, (ws) => termWss.emit('connection', ws, req));
});
termWss.on('connection', (ws, req) => attachTerminalPty(ws, req));
