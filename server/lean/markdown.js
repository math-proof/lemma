/**
 * Markdown documents and the frontpage landing: `md/` listing, `*.md` files →
 * a Vue page with the raw file text, and `md/<lang>/home.md` → raw landing text.
 */
import fs from 'fs/promises';
import path from 'path';
import { REPO_ROOT } from './modulePath.js';
import { jsonForScriptEmbed } from './jsonForScriptEmbed.js';

const MD_ROOT = path.join(REPO_ROOT, 'md');

const HOME_LANGS = ['en', 'zh', 'fr'];

/** Shared by every language version of `home.md`. */
export const HOME_FOOTER_HTML = [
  '<img src="website/png/national_emblem.png" alt="">',
  '<a href="http://www.beian.gov.cn/portal/registerSystemInfo?recordcode=33060202000937"><span>浙公网安备33060202000937号</span></a>',
  '<a href="https://beian.miit.gov.cn/"><span>浙ICP备20017509号-3</span></a>',
].join('\n');

/** Fills `#count` and `#lines` after the landing page is mounted. Paths are relative to `/lean/`. */
export const HOME_COUNT_SCRIPT = `
async function updateStat(element, url) {
  if (!element) return;
  try {
    const response = await fetch(url);
    if (!response.ok) return;
    const value = (await response.text()).trim();
    if (/^\\d+$/.test(value) && Number.isSafeInteger(Number(value))) element.textContent = value;
  } catch {
    // Keep the estimate printed in the home page.
  }
}
for (let i = 0; i < 40; i++) {
  const count = document.querySelector('#count');
  const lines = document.querySelector('#lines');
  if (count || lines) {
    await Promise.all([updateStat(count, 'request/count'), updateStat(lines, 'request/lines')]);
    break;
  }
  await new Promise((resolve) => setTimeout(resolve, 50));
}
`;

/**
 * First supported language in the browser's `Accept-Language` list.
 * @param {string | undefined} accept
 * @returns {'en' | 'zh' | 'fr'}
 */
export function homeLangFromAccept(accept) {
  if (!accept) return 'en';
  const ranked = [];
  for (const raw of accept.split(',')) {
    const match = raw.trim().match(/^([^;]+)(?:;q=([0-9.]+))?$/i);
    if (!match) continue;
    const base = match[1].trim().toLowerCase().split('-')[0];
    const q = match[2] != null ? parseFloat(match[2]) : 1;
    if (!HOME_LANGS.includes(base) || !Number.isFinite(q) || q <= 0) continue;
    ranked.push({ base, q });
  }
  ranked.sort((a, b) => b.q - a.q);
  return ranked[0]?.base || 'en';
}

/**
 * Home page in the requested language, from its first heading down.
 * The text is raw markdown. The search page parses it in the browser.
 * `](../?` is rewritten to `](?` because this page is served at `/lean/`, not under `md/<lang>/`.
 * The beian block is separate so the search page can pin it to the bottom.
 * @param {'en' | 'zh' | 'fr'} [lang]
 * @returns {Promise<{ home: string, footer: string, countScript: string }>}
 */
export async function homeLandingHtml(lang = 'en') {
  const folder = HOME_LANGS.includes(lang) ? lang : 'en';
  const file = path.join(MD_ROOT, folder, 'home.md');
  const text = await fs.readFile(file, 'utf8');
  const heading = text.search(/^# /m);
  const start = heading < 0 ? 0 : heading;
  const prose = text.slice(start)
    .replace(/<script[\s\S]*?<\/script>/g, '')
    .replace(/\]\(\.\.\/\?/g, '](?')
    .trim();
  return { home: prose, footer: HOME_FOOTER_HTML, countScript: HOME_COUNT_SCRIPT };
}

/**
 * Browser GET of a Markdown file under `/md/` returns a Vue page whose prop is
 * the file text. The client parser reads `\[` / `\(` itself.
 * `en|zh|fr/home.md` stays raw: the landing page and the website shell read that source.
 */
export async function handleArxivMarkdown(req, res, next) {
  if (req.method !== 'GET' && req.method !== 'HEAD') return next();
  let rel = req.path || '/';
  try {
    rel = decodeURIComponent(rel);
  } catch {
    return next();
  }
  if (!rel.startsWith('/')) rel = `/${rel}`;
  const relFile = rel.replace(/^\/+/, '');
  if (!/\.md$/i.test(relFile) || rel.includes('..')) return next();
  if (/^(en|zh|fr)\/home\.md$/i.test(relFile)) return next();
  const abs = path.resolve(MD_ROOT, `.${rel}`);
  const root = path.resolve(MD_ROOT);
  if (abs !== root && !abs.startsWith(`${root}${path.sep}`)) {
    res.status(400).type('html').send('<p>Bad path</p>');
    return;
  }
  let source;
  try {
    source = await fs.readFile(abs, 'utf8');
  } catch {
    return next();
  }
  const title = path.basename(abs, '.md');
  const userSegment = req.params.userSegment || path.basename(REPO_ROOT);
  const sourceJson = jsonForScriptEmbed({ source });
  res.set('Content-Type', 'text/html; charset=utf-8');
  if (process.env.NODE_ENV !== 'production') res.set('Cache-Control', 'no-store');
  res.render('markdown', { title, userSegment, sourceJson });
}

/**
 * GET `/md/` and `/md/<dir>/` lists that directory. Files fall through
 * to the Vue markdown page or to static serving.
 */
export async function handleMdListing(req, res, next) {
  if (req.method !== 'GET' && req.method !== 'HEAD') return next();
  let rel = req.path || '/';
  try {
    rel = decodeURIComponent(rel);
  } catch {
    return next();
  }
  if (!rel.startsWith('/')) rel = `/${rel}`;
  if (rel.includes('..') || rel.includes('\0')) return next();
  const relDir = rel.replace(/^\/+|\/+$/g, '');
  const abs = path.resolve(MD_ROOT, relDir);
  const root = path.resolve(MD_ROOT);
  if (abs !== root && !abs.startsWith(`${root}${path.sep}`)) {
    res.status(400).type('html').send('<p>Bad path</p>');
    return;
  }
  let stat;
  try {
    stat = await fs.stat(abs);
  } catch {
    return next();
  }
  if (!stat.isDirectory()) return next();

  const entries = await fs.readdir(abs, { withFileTypes: true });
  const rows = entries
    .filter((ent) => ent.name !== '.' && ent.name !== '..' && !ent.name.startsWith('.'))
    .map((ent) => ({ name: ent.name, dir: ent.isDirectory() }))
    .sort((a, b) => Number(b.dir) - Number(a.dir) || a.name.localeCompare(b.name));

  const userSegment = req.params.userSegment || path.basename(REPO_ROOT);
  const link = (relPath, dir) => {
    const encoded = relPath.split('/').filter(Boolean).map((part) => encodeURIComponent(part)).join('/');
    if (!encoded) return `/${userSegment}/md/`;
    return `/${userSegment}/md/${encoded}${dir ? '/' : ''}`;
  };
  const parent = relDir
    ? link(relDir.split('/').slice(0, -1).join('/'), true)
    : '';
  const list = rows.map((row) => {
    const child = relDir ? `${relDir}/${row.name}` : row.name;
    return { href: link(child, row.dir), label: row.dir ? `${row.name}/` : row.name };
  });
  const title = relDir ? `md/${relDir}` : 'md';
  res.set('Content-Type', 'text/html; charset=utf-8');
  if (process.env.NODE_ENV !== 'production') res.set('Cache-Control', 'no-store');
  res.render('mdList', { title, parent, rows: list });
}


