// VSCode-style Find/Replace widget for CodeMirror 6.
//
// `@codemirror/search` ships a plain full-width bar. This module supplies a
// custom panel through the search() `createPanel` option that imitates the
// VSCode in-editor widget: a floating rounded box at the top-right with two
// rows, icon toggles (Aa / ab / .*), a match counter, prev/next/close icons,
// and an application-owned search history. Up/Down in the Find input walks
// that history (localStorage, plus the optional window.__leanFindHistory
// bridge that persists it in the app settings).

import { runScopeHandlers, EditorView, Decoration, ViewPlugin } from "@codemirror/view";
import { EditorSelection, RangeSetBuilder } from "@codemirror/state";
import {
  SearchQuery, getSearchQuery, setSearchQuery,
  replaceNext, replaceAll, closeSearchPanel,
  searchPanelOpen,
} from "@codemirror/search";

const FIND_HISTORY_KEY = "lean.vscode.findHistory";
const FIND_HISTORY_MAX = 50;

function readLocalFindHistory() {
  try {
    const v = JSON.parse(localStorage.getItem(FIND_HISTORY_KEY) || "[]");
    return Array.isArray(v) ? v.filter((x) => typeof x === "string" && x.trim()) : [];
  } catch { return []; }
}

function writeLocalFindHistory(list) {
  try { localStorage.setItem(FIND_HISTORY_KEY, JSON.stringify(list)); } catch { /* ignore */ }
}

/* Newest first; merges the settings copy with the local copy so entries
   survive even before the server accepts the `findHistory` key. */
function findHistoryList() {
  const fromApp = window.__leanFindHistory?.get?.();
  const merged = [];
  for (const q of [...(Array.isArray(fromApp) ? fromApp : []), ...readLocalFindHistory()]) {
    if (typeof q === "string" && q.trim() && !merged.includes(q)) merged.push(q);
  }
  return merged.slice(0, FIND_HISTORY_MAX);
}

function rememberFindQuery(q) {
  q = String(q || "").trim();
  if (!q) return;
  writeLocalFindHistory([q, ...findHistoryList().filter((x) => x !== q)].slice(0, FIND_HISTORY_MAX));
  try { window.__leanFindHistory?.add?.(q); } catch { /* ignore */ }
}

/** Every CodeMirror on the page. Find treats them as one document, in DOM order. */
const searchViews = new Set();
const searchViewListeners = new Set();

export function registerSearchView(view) {
  searchViews.add(view);
  for (const other of searchViews) {
    if (other === view) continue;
    let q;
    try { q = getSearchQuery(other.state); } catch { continue; }
    if (!q || !q.search) continue;
    view.dispatch({ effects: setSearchQuery.of(q) });
    break;
  }
  for (const fn of searchViewListeners) fn();
}

export function unregisterSearchView(view) {
  searchViews.delete(view);
  for (const fn of searchViewListeners) fn();
}

function viewsInOrder() {
  return [...searchViews].filter((v) => v.dom.isConnected).sort((a, b) => {
    if (a === b) return 0;
    const pos = a.dom.compareDocumentPosition(b.dom);
    if (pos & Node.DOCUMENT_POSITION_FOLLOWING) return -1;
    if (pos & Node.DOCUMENT_POSITION_PRECEDING) return 1;
    return 0;
  });
}

function matchesIn(view, query) {
  if (!query || !query.search || !query.valid) return [];
  const out = [];
  try {
    const cur = query.getCursor(view.state);
    let n = cur.next();
    while (!n.done) {
      out.push(n.value);
      if (out.length >= 2000) break;
      n = cur.next();
    }
  } catch { /* invalid regexp */ }
  return out;
}

function leaveMatch(fromView, toView) {
  if (!fromView || fromView === toView) return;
  const cur = fromView.state.selection.main;
  if (cur.from === cur.to) return;
  fromView.dispatch({
    selection: EditorSelection.cursor(cur.head),
    userEvent: "select.search",
  });
}

function selectMatch(view, match) {
  const sel = EditorSelection.single(match.from, match.to);
  view.dispatch({
    selection: sel,
    effects: EditorView.scrollIntoView(sel.main, { y: "center" }),
    userEvent: "select.search",
  });
  view.dom.scrollIntoView({ block: "nearest", inline: "nearest" });
}

export function broadcastSearchQuery(source, query) {
  for (const v of viewsInOrder()) {
    if (v === source) continue;
    let cur;
    try { cur = getSearchQuery(v.state); } catch { continue; }
    if (cur && cur.eq(query)) continue;
    v.dispatch({ effects: setSearchQuery.of(query) });
  }
}

function activeMatchView(view, query, views) {
  for (const v of views) {
    const sel = v.state.selection.main;
    if (sel.from === sel.to) continue;
    if (matchesIn(v, query).some((m) => m.from === sel.from && m.to === sel.to))
      return v;
  }
  return view;
}

/** Next match after the caret, walking editors in document order and wrapping. */
export function pageFindNext(view, query) {
  const views = viewsInOrder();
  if (!views.length || !query || !query.search || !query.valid) return false;
  const active = activeMatchView(view, query, views);
  let idx = views.indexOf(active);
  if (idx < 0) idx = 0;
  const from = active.state.selection.main.to;
  const here = matchesIn(views[idx], query).find((m) => m.from >= from);
  if (here) {
    if (active !== views[idx]) leaveMatch(active, views[idx]);
    selectMatch(views[idx], here);
    return true;
  }
  for (let step = 1; step <= views.length; step++) {
    const v = views[(idx + step) % views.length];
    const ms = matchesIn(v, query);
    if (!ms.length) continue;
    leaveMatch(active, v);
    selectMatch(v, ms[0]);
    return true;
  }
  return false;
}

export function pageFindPrevious(view, query) {
  const views = viewsInOrder();
  if (!views.length || !query || !query.search || !query.valid) return false;
  const active = activeMatchView(view, query, views);
  let idx = views.indexOf(active);
  if (idx < 0) idx = 0;
  const before = active.state.selection.main.from;
  const here = matchesIn(views[idx], query).filter((m) => m.to <= before);
  if (here.length) {
    selectMatch(views[idx], here[here.length - 1]);
    return true;
  }
  for (let step = 1; step <= views.length; step++) {
    const v = views[(idx - step + views.length) % views.length];
    const ms = matchesIn(v, query);
    if (!ms.length) continue;
    leaveMatch(active, v);
    selectMatch(v, ms[ms.length - 1]);
    return true;
  }
  return false;
}

export function pageReplaceNext(view, query) {
  if (!query || !query.search || !query.valid) return false;
  const views = viewsInOrder();
  const active = activeMatchView(view, query, views);
  const sel = active.state.selection.main;
  const onMatch = matchesIn(active, query).some((m) => m.from === sel.from && m.to === sel.to);
  if (!onMatch) return pageFindNext(view, query);
  const moved = replaceNext(active);
  if (!moved) return pageFindNext(active, query);
  const after = active.state.selection.main;
  const stillHere = matchesIn(active, query).some((m) => m.from === after.from && m.to === after.to);
  if (stillHere) return true;
  return pageFindNext(active, query);
}

export function pageReplaceAll(view, query) {
  if (!query || !query.search || !query.valid) return false;
  broadcastSearchQuery(view, query);
  let any = false;
  for (const v of viewsInOrder()) {
    if (v.state.readOnly) continue;
    if (replaceAll(v)) any = true;
  }
  return any;
}

export function pageMatchStats(anchor, query) {
  let total = 0;
  let current = 0;
  let capped = false;
  if (!query || !query.search || !query.valid) return { total, current, capped };
  outer: for (const v of viewsInOrder()) {
    const head = v.state.selection.main;
    for (const m of matchesIn(v, query)) {
      total++;
      if (head.from === m.from && head.to === m.to) current = total;
      if (total >= 2000) { capped = true; break outer; }
    }
  }
  return { total, current, capped };
}

const matchMark = Decoration.mark({ class: "cm-searchMatch" });
const selectedMatchMark = Decoration.mark({ class: "cm-searchMatch cm-searchMatch-selected" });

/** Highlights in editors that do not own the open panel (that one uses the built-in highlighter). */
export const sharedSearchHighlight = ViewPlugin.fromClass(class {
  constructor(view) {
    this.decorations = this.build(view);
  }
  update(update) {
    let queryChanged = false;
    for (const tr of update.transactions) {
      for (const eff of tr.effects) {
        if (eff.is(setSearchQuery)) queryChanged = true;
      }
    }
    if (queryChanged || update.docChanged || update.selectionSet || update.viewportChanged)
      this.decorations = this.build(update.view);
  }
  build(view) {
    if (searchPanelOpen(view.state)) return Decoration.none;
    let q;
    try { q = getSearchQuery(view.state); } catch { return Decoration.none; }
    if (!q || !q.valid || !q.search) return Decoration.none;
    const builder = new RangeSetBuilder();
    try {
      for (const range of view.visibleRanges) {
        const cur = q.getCursor(view.state, range.from, range.to);
        let n = cur.next();
        while (!n.done) {
          const m = n.value;
          const selected = view.state.selection.ranges.some((r) => r.from === m.from && r.to === m.to);
          if (m.from < m.to) builder.add(m.from, m.to, selected ? selectedMatchMark : matchMark);
          n = cur.next();
        }
      }
    } catch { return Decoration.none; }
    return builder.finish();
  }
}, { decorations: (v) => v.decorations });

function h(tag, cls, kids = []) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  for (const k of kids) if (k != null) e.append(k);
  return e;
}

function codicon(name) {
  return h("span", `codicon codicon-${name}`);
}

let stylesInjected = false;
function ensureStyles() {
  if (stylesInjected || typeof document === "undefined") return;
  stylesInjected = true;
  const style = document.createElement("style");
  style.id = "cm-vscode-find-styles";
  style.textContent = `
@font-face {
  font-family: 'codicon';
  src: url(ico/codicon.ttf) format('truetype');
  font-weight: normal;
  font-style: normal;
}
.cm-panels.cm-vs-panel-host { background: transparent !important; border: 0 !important; padding: 0 !important; }
.cm-editor > .cm-panels.cm-vs-panel-host {
  position: absolute !important; top: 8px !important; right: 24px !important;
  left: auto !important; width: 372px !important; z-index: 40 !important;
}
#cm-global-search-host .cm-panels.cm-vs-panel-host { display: flex; justify-content: flex-end; padding-right: 16px !important; }
.cm-vscode-search {
  box-sizing: border-box; width: 372px; padding: 4px 5px;
  background: #252526; border: 1px solid #454545; border-radius: 6px;
  box-shadow: 0 2px 8px rgba(0,0,0,.36); color: #cccccc;
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", system-ui, sans-serif;
  font-size: 12px; display: flex; flex-direction: column; gap: 3px;
}
.cm-vscode-search * { box-sizing: border-box; }
.cm-vs-row { display: flex; align-items: center; gap: 2px; }
.cm-vs-replace-row[hidden] { display: none; }
.cm-vs-field {
  position: relative; flex: 1 1 auto; min-width: 0; height: 22px;
  display: flex; align-items: center;
  background: #3c3c3c; border: 1px solid transparent; border-radius: 3px;
}
.cm-vs-field:focus-within { border-color: #007fd4; }
.cm-vs-input {
  flex: 1 1 auto; min-width: 0; height: 20px; padding: 0 6px;
  background: transparent; border: 0; border-radius: 3px;
  color: #cccccc; font-size: 12px; font-family: inherit; outline: none;
}
.cm-vs-input::placeholder { color: #8c8c8c; }
.cm-vs-toggle {
  flex: 0 0 auto; height: 20px; min-width: 20px; padding: 0; margin-right: 1px;
  display: flex; align-items: center; justify-content: center;
  background: transparent; border: 1px solid transparent; border-radius: 2px;
  color: #cccccc; font-size: 11px; font-family: inherit; cursor: pointer;
}
.cm-vs-toggle:hover { background: rgba(255, 255, 255, 0.12); }
.cm-vs-toggle.on { background: rgba(0, 127, 212, 0.2); border-color: #007fd4; color: #ffffff; }
.cm-vs-count {
  flex: 0 0 auto; height: 22px; margin-left: 2px; padding: 0 4px;
  display: flex; align-items: center; justify-content: center;
  color: #cccccc; font-size: 11px; white-space: nowrap;
}
.cm-vs-expand-spacer { flex: 0 0 auto; width: 22px; }
.cm-vs-icon {
  flex: 0 0 auto; width: 22px; height: 22px; padding: 0;
  display: flex; align-items: center; justify-content: center;
  background: transparent; border: 1px solid transparent; border-radius: 3px;
  color: #cccccc; cursor: pointer;
}
.cm-vs-icon:hover { background: #3c3c3c; }
.cm-vs-icon:disabled { opacity: 0.4; cursor: default; }
.cm-vs-icon:disabled:hover { background: transparent; }
.cm-vscode-search .codicon {
  font: normal normal normal 16px/1 codicon;
  display: inline-block; text-align: center; text-transform: none;
  text-rendering: auto; font-synthesis: none; -webkit-font-smoothing: antialiased;
}
.cm-vscode-search .codicon-case-sensitive:before { content: "\\eab1"; }
.cm-vscode-search .codicon-whole-word:before { content: "\\eb7e"; }
.cm-vscode-search .codicon-regex:before { content: "\\eb38"; }
.cm-vscode-search .codicon-arrow-up:before { content: "\\eaa1"; }
.cm-vscode-search .codicon-arrow-down:before { content: "\\ea9a"; }
.cm-vscode-search .codicon-close:before { content: "\\ea76"; }
.cm-vscode-search .codicon-replace:before { content: "\\eb3d"; }
.cm-vscode-search .codicon-replace-all:before { content: "\\eb3c"; }
.cm-vscode-search .codicon-chevron-right:before { content: "\\eab6"; }
.cm-vscode-search .codicon-chevron-down:before { content: "\\eab4"; }
`;
  document.head.appendChild(style);
}

export class VSCodeSearchPanel {
  constructor(view) {
    this.view = view;
    this.top = true;
    this.query = getSearchQuery(view.state);
    this.historyIndex = -1;
    this.historyDraft = "";
    this.replaceOpen = false;
    this.build();
    this.syncFromQuery(this.query);
  }

  build() {
    this.searchInput = h("input", "cm-vs-input");
    this.searchInput.name = "search";
    this.searchInput.placeholder = "Find (↑↓ for history)";
    this.searchInput.setAttribute("main-field", "true");
    this.searchInput.autocomplete = "off";
    this.searchInput.spellcheck = false;

    this.toggleCase = this.mkToggle("case-sensitive", "Match Case (Alt+C)", "caseSensitive");
    this.toggleWord = this.mkToggle("whole-word", "Match Whole Word (Alt+W)", "wholeWord");
    this.toggleRegex = this.mkToggle("regex", "Use Regular Expression (Alt+R)", "regexp");

    // VSCode keeps the three toggles inside the Find edit box.
    const findField = h("div", "cm-vs-field", [
      this.searchInput, this.toggleCase, this.toggleWord, this.toggleRegex,
    ]);

    this.countEl = h("span", "cm-vs-count");
    this.countEl.hidden = true;

    // VSCode's left chevron expands/collapses the Replace row.
    this.expandBtn = this.mkIcon("toggle-replace", "Toggle Replace", "chevron-right");
    this.expandBtn.addEventListener("click", () => this.toggleReplace());

    this.prevBtn = this.mkIcon("prev", "Previous Match (Shift+F3)", "arrow-up");
    this.nextBtn = this.mkIcon("next", "Next Match (F3)", "arrow-down");
    const closeBtn = this.mkIcon("close", "Close (Escape)", "close");
    this.prevBtn.addEventListener("click", () => { rememberFindQuery(this.searchInput.value); pageFindPrevious(this.view, this.query); this.updateCount(); this.searchInput.focus(); });
    this.nextBtn.addEventListener("click", () => { rememberFindQuery(this.searchInput.value); pageFindNext(this.view, this.query); this.updateCount(); this.searchInput.focus(); });
    closeBtn.addEventListener("click", () => closeSearchPanel(this.view));

    const findRow = h("div", "cm-vs-row", [
      this.expandBtn, findField, this.countEl, this.prevBtn, this.nextBtn, closeBtn,
    ]);

    this.replaceInput = h("input", "cm-vs-input");
    this.replaceInput.name = "replace";
    this.replaceInput.placeholder = "Replace";
    this.replaceInput.autocomplete = "off";
    this.replaceInput.spellcheck = false;
    this.replaceInput.style.paddingRight = "6px";
    const replaceField = h("div", "cm-vs-field", [this.replaceInput]);
    const replaceBtn = this.mkIcon("replace", "Replace", "replace");
    const replaceAllBtn = this.mkIcon("replaceAll", "Replace All", "replace-all");
    replaceBtn.addEventListener("click", () => { rememberFindQuery(this.searchInput.value); pageReplaceNext(this.view, this.query); this.updateCount(); });
    replaceAllBtn.addEventListener("click", () => { rememberFindQuery(this.searchInput.value); pageReplaceAll(this.view, this.query); this.updateCount(); });
    this.replaceRow = h("div", "cm-vs-row cm-vs-replace-row", [
      h("span", "cm-vs-expand-spacer"), replaceField, replaceBtn, replaceAllBtn,
    ]);
    this.replaceRow.hidden = true;

    const root = h("div", "cm-vscode-search", [findRow, this.replaceRow]);
    root.setAttribute("role", "search");
    this.dom = root;

    this.searchInput.addEventListener("input", () => { this.historyIndex = -1; this.commit(); this.updateCount(); });
    this.replaceInput.addEventListener("input", () => this.commit());
    root.addEventListener("keydown", (e) => this.onKeydown(e));
  }

  mkToggle(icon, title, key) {
    const b = h("button", "cm-vs-toggle", [codicon(icon)]);
    b.type = "button";
    b.title = title;
    b.setAttribute("aria-pressed", "false");
    b.addEventListener("mousedown", (e) => e.preventDefault());
    b.addEventListener("click", () => this.toggle(key));
    return b;
  }

  mkIcon(name, title, icon) {
    const b = h("button", "cm-vs-icon");
    b.type = "button";
    b.name = name;
    b.title = title;
    b.setAttribute("aria-label", title);
    b.append(codicon(icon));
    b.addEventListener("mousedown", (e) => e.preventDefault());
    return b;
  }

  toggle(key) {
    this.opts[key] = !this.opts[key];
    this.commit();
    this.updateToggles();
    this.updateCount();
    this.searchInput.focus();
  }

  updateToggles() {
    const set = (btn, on) => {
      btn.classList.toggle("on", on);
      btn.setAttribute("aria-pressed", on ? "true" : "false");
    };
    set(this.toggleCase, this.opts.caseSensitive);
    set(this.toggleWord, this.opts.wholeWord);
    set(this.toggleRegex, this.opts.regexp);
  }

  toggleReplace() {
    this.replaceOpen = !this.replaceOpen;
    this.replaceRow.hidden = !this.replaceOpen;
    this.expandBtn.replaceChildren(
      codicon(this.replaceOpen ? "chevron-down" : "chevron-right"),
    );
    if (this.replaceOpen) this.replaceInput.focus();
  }

  setNavEnabled(on) {
    if (this.prevBtn) this.prevBtn.disabled = !on;
    if (this.nextBtn) this.nextBtn.disabled = !on;
  }

  commit() {
    const q = new SearchQuery({
      search: this.searchInput.value,
      replace: this.replaceInput.value,
      caseSensitive: this.opts.caseSensitive,
      wholeWord: this.opts.wholeWord,
      regexp: this.opts.regexp,
      literal: !!this.query.literal,
    });
    if (q.eq(this.query)) return;
    this.query = q;
    this.view.dispatch({ effects: setSearchQuery.of(q) });
    broadcastSearchQuery(this.view, q);
  }

  syncFromQuery(q) {
    const s = q;
    this.searchInput.value = s.search || "";
    this.replaceInput.value = s.replace || "";
    this.opts = {
      caseSensitive: !!s.caseSensitive,
      wholeWord: !!s.wholeWord,
      regexp: !!s.regexp,
    };
    this.updateToggles();
    this.updateCount();
  }

  update(update) {
    for (const tr of update.transactions) {
      for (const eff of tr.effects) {
        if (eff.is(setSearchQuery) && !eff.value.eq(this.query)) {
          this.query = eff.value;
          this.syncFromQuery(eff.value);
        }
      }
    }
    if (update.docChanged || update.selectionSet) this.updateCount();
  }

  updateCount() {
    if (!this.countEl) return;
    const q = this.query || getSearchQuery(this.view.state);
    const text = q.search;
    if (!text) {
      this.countEl.hidden = false;
      this.countEl.textContent = "No results";
      this.setNavEnabled(false);
      return;
    }
    let stats;
    try {
      stats = pageMatchStats(this.view, q);
    } catch {
      this.countEl.hidden = false;
      this.countEl.textContent = "No results";
      this.setNavEnabled(false);
      return;
    }
    this.countEl.hidden = false;
    this.countEl.textContent = stats.total === 0
      ? "No results"
      : `${stats.current || 1} of ${stats.total}${stats.capped ? "+" : ""}`;
    this.setNavEnabled(stats.total > 0);
  }

  onKeydown(e) {
    if (runScopeHandlers(this.view, e, "search-panel")) {
      e.preventDefault();
      return;
    }
    const onFind = e.target === this.searchInput;
    const onReplace = e.target === this.replaceInput;
    if (onFind) {
      if (e.key === "Enter") {
        e.preventDefault();
        rememberFindQuery(this.searchInput.value);
        (e.shiftKey ? pageFindPrevious : pageFindNext)(this.view, this.query);
        this.updateCount();
        this.searchInput.focus();
        return;
      }
      if (e.key === "ArrowUp" || e.key === "ArrowDown") {
        this.historyKey(e);
        return;
      }
      if (e.altKey && !e.ctrlKey && !e.metaKey) {
        const k = e.key.toLowerCase();
        if (k === "c") { e.preventDefault(); this.toggle("caseSensitive"); return; }
        if (k === "w") { e.preventDefault(); this.toggle("wholeWord"); return; }
        if (k === "r") { e.preventDefault(); this.toggle("regexp"); return; }
      }
    } else if (onReplace && e.key === "Enter") {
      e.preventDefault();
      rememberFindQuery(this.searchInput.value);
      pageReplaceNext(this.view, this.query);
      this.updateCount();
    }
  }

  historyKey(e) {
    const items = findHistoryList();
    if (!items.length) return;
    e.preventDefault();
    e.stopPropagation();
    if (e.key === "ArrowUp") {
      if (this.historyIndex === -1) this.historyDraft = this.searchInput.value;
      this.historyIndex = this.historyIndex === -1
        ? 0
        : Math.min(this.historyIndex + 1, items.length - 1);
      this.searchInput.value = items[this.historyIndex];
    } else {
      if (this.historyIndex === -1) return;
      this.historyIndex -= 1;
      this.searchInput.value = this.historyIndex < 0
        ? this.historyDraft
        : items[this.historyIndex];
    }
    this.commit();
    this.updateCount();
  }

  mount() {
    ensureStyles();
    if (this.dom.parentElement) this.dom.parentElement.classList.add("cm-vs-panel-host");
    this.searchInput.focus();
    this.searchInput.select();
  }
}

ensureStyles();
