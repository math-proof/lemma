<template>
  <aside class="sidebar search-view" :style="{ width: sidebarWidth + 'px' }">
    <div class="scm-header">
      <div class="scm-title"><span class="scm-name">Search</span></div>
      <div class="scm-actions">
        <button class="icon-btn" title="Refresh" @click="runSearch()"><span class="codicon codicon-refresh" aria-hidden="true"></span></button>
        <button class="icon-btn" title="Clear Search Results" @click="clearResults()"><span class="codicon codicon-clear-all" aria-hidden="true"></span></button>
        <button class="icon-btn" title="Open New Search Editor" @click="openEditor()"><span class="codicon codicon-new-file" aria-hidden="true"></span></button>
        <button class="icon-btn" :class="{ active: viewAsTree }" :title="viewAsTree ? 'View as List' : 'View as Tree'" @click="toggleViewAsTree()"><span class="codicon" :class="viewAsTree ? 'codicon-list-flat' : 'codicon-list-tree'" aria-hidden="true"></span></button>
        <button class="icon-btn" title="Collapse All" @click="collapseAll()"><span class="codicon codicon-collapse-all" aria-hidden="true"></span></button>
      </div>
    </div>

    <div class="search-box">
      <div class="search-row">
      <button v-if="self.$parent?.readOnly === false" class="search-details-toggle" title="Toggle Replace" @click="replaceOpen = !replaceOpen">
        <span class="codicon" :class="replaceOpen ? 'codicon-chevron-down' : 'codicon-chevron-right'" aria-hidden="true"></span>
      </button>
      <div class="search-input-wrap">
        <input class="search-input" v-model="query" @keydown.enter.prevent="runSearch()"
               @keydown.up.prevent="moveHistory('query', 1)" @keydown.down.prevent="moveHistory('query', -1)"
               @input="histories.query.index = -1"
               placeholder="Search (↑↓ for history)" spellcheck="false" autocomplete="off">
        <div class="search-options">
          <button class="search-opt" :class="{ active: caseSensitive }" title="Match Case (Alt+C)" @click="toggleCase()"><span class="codicon codicon-case-sensitive" aria-hidden="true"></span></button>
          <button class="search-opt" :class="{ active: wholeWord }" title="Match Whole Word (Alt+W)" @click="toggleWholeWord()"><span class="codicon codicon-whole-word" aria-hidden="true"></span></button>
          <button class="search-opt" :class="{ active: regex }" title="Use Regular Expression (Alt+R)" @click="toggleRegex()"><span class="codicon codicon-regex" aria-hidden="true"></span></button>
        </div>
      </div>
      </div>

      <div v-if="replaceOpen && self.$parent?.readOnly === false" class="search-row">
        <span class="replace-spacer"></span>
        <div class="search-input-wrap">
          <input class="search-input replace-input" v-model="replaceQuery"
                 @keydown.up.prevent="moveHistory('replaceQuery', 1)" @keydown.down.prevent="moveHistory('replaceQuery', -1)"
                 @input="histories.replaceQuery.index = -1"
                 placeholder="Replace (↑↓ for history)" spellcheck="false" autocomplete="off"
                 @keydown.enter.prevent="replaceAll()">
          <div class="search-options">
            <button class="search-opt" :class="{ active: preserveCase }" title="Preserve Case" @click="preserveCase = !preserveCase"><span class="codicon codicon-preserve-case" aria-hidden="true"></span></button>
            <button class="search-opt" title="Replace All" :disabled="!query.trim()" @click="replaceAll()"><span class="codicon codicon-replace-all" aria-hidden="true"></span></button>
          </div>
        </div>
      </div>

      <div class="search-details-actions">
        <button class="search-details-toggle" title="Toggle Search Details (Ctrl+Shift+J)" @click="toggleDetails">
          <span class="codicon codicon-ellipsis" aria-hidden="true"></span>
        </button>
      </div>

      <div v-if="detailsOpen" class="search-details">
        <div class="sd-label">files to include</div>
        <div class="sd-field">
          <input class="sd-input" v-model="include" spellcheck="false" autocomplete="off"
                 @keydown.up.prevent="moveHistory('include', 1)" @keydown.down.prevent="moveHistory('include', -1)"
                 @input="histories.include.index = -1"
                 placeholder="e.g. *.ts, src/**/include (↑↓ for history)"
                 @keydown.enter.prevent="runSearch()">
          <button class="sd-btn" :class="{ active: onlyChangedFiles }"
                  title="Search only in Changed Files (Source Control)"
                  @click="toggleOnlyChangedFiles()"><span class="codicon codicon-edit" aria-hidden="true"></span></button>
          <button class="sd-btn" :class="{ active: onlyOpenEditors }"
                  title="Search only in Open Editors"
                  @click="toggleOnlyOpenEditors()"><span class="codicon codicon-open-preview" aria-hidden="true"></span></button>
        </div>
        <div class="sd-label">files to exclude</div>
        <div class="sd-field">
          <input class="sd-input" v-model="exclude" spellcheck="false" autocomplete="off"
                 @keydown.up.prevent="moveHistory('exclude', 1)" @keydown.down.prevent="moveHistory('exclude', -1)"
                 @input="histories.exclude.index = -1"
                 placeholder="e.g. *.ts, src/**/exclude (↑↓ for history)"
                 @keydown.enter.prevent="runSearch()">
          <button class="sd-btn" :class="{ active: useExcludeSettings }"
                  title="Use Exclude Settings and Ignore Files"
                  @click="toggleUseExcludeSettings()"><span class="codicon codicon-settings-gear" aria-hidden="true"></span></button>
        </div>
      </div>
    </div>

    <div v-if="loading" class="search-summary">Searching…</div>
    <div v-else-if="results" class="search-summary">
      <span>{{ results.total }} {{ results.total === 1 ? 'result' : 'results' }} in {{ results.fileCount }} {{ results.fileCount === 1 ? 'file' : 'files' }}</span>
      <a class="search-open-editor" @click.prevent="openEditor()">Open in editor</a>
    </div>

    <div class="search-results" @mouseleave="focusPath('')">
      <div v-if="error" class="search-error">{{ error }}</div>
      <div v-if="results && !results.files.length" class="sidebar-empty">No results found.</div>
      <template v-for="(row, i) in rows" :key="i">
        <div v-if="row.type === 'folder'" class="sr-folder" :style="{ paddingLeft: (10 + row.depth * 12) + 'px' }" @click="toggleFolder(row.path)">
          <span class="sr-chevron">{{ collapsed[row.path] ? '▸' : '▾' }}</span>
          <span class="sr-folder-name">{{ row.name }}</span>
          <span class="sr-count">{{ row.count }}</span>
        </div>
        <div v-else-if="row.type === 'file'" class="sr-file" :style="{ paddingLeft: (10 + row.depth * 12) + 'px' }" @click="toggleFile(row.file.path)" @mousemove="focusPath(row.file.path)">
          <span class="sr-chevron">{{ collapsed[row.file.path] ? '▸' : '▾' }}</span>
          <span class="sr-file-name">{{ baseName(row.file.path) }}</span>
          <span class="sr-file-dir">{{ dirName(row.file.path) }}</span>
          <span class="sr-count">{{ row.file.matches.length }}</span>
        </div>
        <div v-else class="sr-match" :style="{ paddingLeft: (10 + row.depth * 12) + 'px' }" @click="openResult(row.file.path, row.match.line)" @mousemove="focusPath(row.file.path)">
          <span class="sr-line">{{ row.match.line }}</span>
          <span class="sr-text"><template v-for="(p, j) in highlightParts(row.match.text)" :key="j"><mark v-if="p.hit">{{ p.text }}</mark><template v-else>{{ p.text }}</template></template></span>
        </div>
      </template>
    </div>
  </aside>
</template>

<script>
/* Activity-bar entry contributed by this view (rendered generically by vscode.vue). */
export const activity = {
  id: 'search',
  title: 'Search (Ctrl+Shift+F)',
  icon: 'codicon-search',
};
</script>

<script setup>
import Vue from "../js/vue.js";
import axios from "axios";

const props = defineProps({
});

// The search sidebar owns its persisted view state. It used to live in the
// parent's shared `lean.vscode.frontend` blob under `searchSidebar`; read that
// copy once as a migration fallback.
const SEARCH_SIDEBAR_KEY = 'lean.vscode.searchSidebar';
const SEARCH_HISTORY_KEY = 'lean.vscode.searchHistory';

function readInitialState() {
  try {
    const raw = JSON.parse(localStorage.getItem(SEARCH_SIDEBAR_KEY) || 'null');
    if (raw && typeof raw === 'object') return raw;
  } catch { /* unreadable value → fall through to defaults */ }
  try {
    const shared = JSON.parse(localStorage.getItem('lean.vscode.frontend') || 'null');
    if (!shared || typeof shared !== 'object') return {};
    const legacy = shared.searchSidebar && typeof shared.searchSidebar === 'object'
      ? { ...shared.searchSidebar } : {};
    // Older settings kept the details toggle as a top-level key.
    if (typeof legacy.detailsOpen !== 'boolean' && typeof shared.searchDetailsOpen === 'boolean')
      legacy.detailsOpen = shared.searchDetailsOpen;
    if (Object.keys(legacy).length) writeInitialState(legacy);
    return legacy;
  } catch {
    return {};
  }
}

function writeInitialState(state) {
  try { localStorage.setItem(SEARCH_SIDEBAR_KEY, JSON.stringify(state)); } catch { /* private mode */ }
}

function historyEntry(key, item) {
  // Legacy queries have no saved scope. Never inherit the previous query's filters.
  if (typeof item === 'string') {
    if (!item.trim()) return null;
    if (key !== SEARCH_HISTORY_KEY) return item;
    return {
      query: item, include: '', exclude: '',
      caseSensitive: false, wholeWord: false, regex: false,
      useExcludeSettings: true, onlyOpenEditors: false, onlyChangedFiles: false,
    };
  }
  if (key !== SEARCH_HISTORY_KEY || typeof item?.query !== 'string' || !item.query.trim()) return null;
  const entry = { query: item.query };
  for (const field of ['include', 'exclude', 'caseSensitive', 'wholeWord', 'regex',
                       'useExcludeSettings', 'onlyOpenEditors', 'onlyChangedFiles']) {
    if (typeof item[field] !== (field === 'include' || field === 'exclude' ? 'string' : 'boolean')) return null;
    entry[field] = item[field];
  }
  return entry;
}

function readSearchHistory(key) {
  try {
    const raw = JSON.parse(localStorage.getItem(key) || '[]');
    if (!Array.isArray(raw)) return [];
    const seen = new Set();
    const list = [];
    for (const item of raw) {
      const entry = historyEntry(key, item);
      const id = JSON.stringify(entry);
      if (!entry || seen.has(id)) continue;
      seen.add(id);
      list.push(entry);
      if (list.length >= 50) break;
    }
    return list;
  } catch {
    return [];
  }
}

function fieldHistory(field) {
  const key = field === 'query' ? SEARCH_HISTORY_KEY : SEARCH_HISTORY_KEY + '.' + field;
  return { key, entries: readSearchHistory(key), index: -1, draft: '' };
}

const initial = readInitialState();
const initialString = (key) => typeof initial[key] === 'string' ? initial[key] : '';
const initialBool = (key) => initial[key] === true;

const self = new Vue({
  props,

  data() {
    return {
      query: initialString('query'),
      loading: false,
      results: null,      // { files:[{path,matches:[{line,text}]}], total, fileCount }
      error: '',
      viewAsTree: initialBool('viewAsTree'),
      collapsed: {},      // file/folder path -> true when collapsed
      caseSensitive: initialBool('caseSensitive'),
      wholeWord: initialBool('wholeWord'),
      regex: initialBool('regex'),
      include: initialString('include'),
      exclude: initialString('exclude'),
      useExcludeSettings: initial.useExcludeSettings !== false,
      onlyOpenEditors: initialBool('onlyOpenEditors'),
      onlyChangedFiles: initialBool('onlyChangedFiles'),
      // Replace (VSCode: Toggle Replace arrow in the search box)
      replaceOpen: initialBool('replaceOpen'),
      replaceQuery: initialString('replaceQuery'),
      preserveCase: initialBool('preserveCase'),
      // Include/exclude details panel (Toggle Search Details).
      detailsOpen: initialBool('detailsOpen'),
      histories: {
        query: fieldHistory('query'),
        replaceQuery: fieldHistory('replaceQuery'),
        include: fieldHistory('include'),
        exclude: fieldHistory('exclude'),
      },
      // Path of the result row currently under the pointer; Shift+Alt+C in the
      // parent reads it through the Search ref. Cleared on mouseleave/unmount.
      searchFocusPath: '',
    };
  },

  computed: {
    /* Parent-owned editor/git state, read directly instead of through props. */
    status() {
      return this.$parent?.currentStatus ?? { staged: [], changes: [] };
    },
    openPaths() {
      return this.$parent?.searchOpenPaths ?? [];
    },
    statusLoaded() {
      return this.$parent?.statusLoaded ?? false;
    },
    /* Sidebar width is parent-owned UI state; read it directly (reactive). */
    sidebarWidth() {
      return this.$parent?.sidebarWidth ?? 260;
    },
    /* Flattened rows for the Search view: flat file groups, or a nested folder
       tree, with each file's matches expanded unless collapsed. */
    rows() {
      const res = this.results;
      if (!res || !res.files || !res.files.length) return [];
      const rows = [];
      const pushMatches = (file, depth) => {
        if (this.collapsed[file.path]) return;
        for (const m of file.matches) rows.push({ type: 'match', depth, file, match: m });
      };
      if (!this.viewAsTree) {
        for (const f of res.files) {
          rows.push({ type: 'file', depth: 0, file: f });
          pushMatches(f, 1);
        }
        return rows;
      }
      const tree = this.compactTree(this.buildTree(res.files));
      // Total matches in a subtree, shown as the folder row's badge
      // (real VSCode: "Lemma / Vector  7").
      const countOf = (nodes) => nodes.reduce((sum, n) => (
        sum + (n.type === 'file' ? n.file.matches.length : countOf(n.children))
      ), 0);
      const walk = (nodes, depth) => {
        for (const n of nodes) {
          if (n.type === 'file') {
            rows.push({ type: 'file', depth, file: n.file });
            pushMatches(n.file, depth + 1);
          } else {
            rows.push({ type: 'folder', depth, name: n.name, path: n.path, count: countOf(n.children) });
            if (!this.collapsed[n.path]) walk(n.children, depth + 1);
          }
        }
      };
      walk(tree, 0);
      return rows;
    },
    /* Criteria and view state worth restoring after a reload. Results are not
       persisted; a saved query is re-run on mount. */
    searchState() {
      return {
        query: this.query,
        replaceQuery: this.replaceQuery,
        replaceOpen: this.replaceOpen,
        preserveCase: this.preserveCase,
        caseSensitive: this.caseSensitive,
        wholeWord: this.wholeWord,
        regex: this.regex,
        include: this.include,
        exclude: this.exclude,
        useExcludeSettings: this.useExcludeSettings,
        onlyOpenEditors: this.onlyOpenEditors,
        onlyChangedFiles: this.onlyChangedFiles,
        viewAsTree: this.viewAsTree,
        detailsOpen: this.detailsOpen,
      };
    },
  },

  watch: {
    searchState: {
      deep: true,
      handler(state) { writeInitialState(state); },
    },
    statusLoaded(loaded) {
      // "Search only in Changed Files" needs the parent's git status before
      // the restored query can be filtered correctly.
      if (loaded && this._pendingRestoreSearch) {
        this._pendingRestoreSearch = false;
        this.runSearch(false);
      }
    },
  },

  mounted() {
    writeInitialState(this.searchState);
    if (this.query.trim()) {
      if (this.onlyChangedFiles && !this.statusLoaded) {
        this._pendingRestoreSearch = true;
      } else {
        this.runSearch(false);
      }
    }
    // VSCode search option keybindings (Alt+C / Alt+W / Alt+R). The search
    // sidebar only exists while the Search view is active, mirroring the
    // previous `activity === 'search'` guard in the parent's global handler.
    this._onKeydown = (e) => {
      if (!e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
      const ae = document.activeElement;
      if (ae && typeof ae.closest === 'function' && ae.closest('.xterm-host')) return;
      if (e.code === 'KeyC') { this.toggleCase(); e.preventDefault(); return; }
      if (e.code === 'KeyW') { this.toggleWholeWord(); e.preventDefault(); return; }
      if (e.code === 'KeyR') { this.toggleRegex(); e.preventDefault(); return; }
    };
    window.addEventListener('keydown', this._onKeydown);
  },

  unmounted() {
    window.removeEventListener('keydown', this._onKeydown);
    // Do not leave the last hovered result path behind: the parent reads it
    // through this component's ref for Shift+Alt+C, and a stale value would
    // copy an unrelated file after the view was switched away.
    this.searchFocusPath = '';
  },

  methods: {
    /* ---- helpers ---- */
    baseName(p) {
      const i = p.lastIndexOf('/');
      return i >= 0 ? p.slice(i + 1) : p;
    },
    dirName(p) {
      const i = p.lastIndexOf('/');
      return i >= 0 ? p.slice(0, i) : '';
    },
    /* Build a nested folder tree from a flat list of file entries. */
    buildTree(files) {
      const root = { folders: {}, files: [] };
      for (const f of files) {
        const parts = String(f.path).split('/');
        let node = root;
        let acc = '';
        for (let i = 0; i < parts.length - 1; i++) {
          const seg = parts[i];
          acc = acc ? acc + '/' + seg : seg;
          if (!node.folders[seg]) node.folders[seg] = { name: seg, path: acc, folders: {}, files: [] };
          node = node.folders[seg];
        }
        node.files.push(f);
      }
      const conv = (nd) => {
        const folders = Object.keys(nd.folders).sort().map(k => ({
          type: 'folder', name: k, path: nd.folders[k].path,
          children: conv(nd.folders[k]),
        }));
        const fs = nd.files.slice().sort((a, b) => a.path.localeCompare(b.path))
          .map(f => ({ type: 'file', file: f }));
        return [...folders, ...fs];
      };
      return conv(root);
    },
    /* Compact single-child folder chains into one breadcrumb row. */
    compactTree(nodes) {
      const out = [];
      for (const n of nodes) {
        if (n.type === 'file') { out.push(n); continue; }
        let name = n.name;
        let path = n.path;
        let children = n.children;
        while (children.length === 1 && children[0].type === 'folder') {
          const c = children[0];
          name = name + ' / ' + c.name;
          path = c.path;
          children = c.children;
        }
        out.push({ type: 'folder', name, path, children: this.compactTree(children) });
      }
      return out;
    },
    /* Split a result line into normal/highlighted parts, honouring the
       match-case / whole-word / regex options. */
    highlightParts(text) {
      const q = this.query.trim();
      if (!q) return [{ text, hit: false }];
      let re;
      try {
        if (this.regex) {
          re = new RegExp(q, this.caseSensitive ? 'g' : 'gi');
        } else {
          let src = q.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
          if (this.wholeWord) src = `\\b${src}\\b`;
          re = new RegExp(src, this.caseSensitive ? 'g' : 'gi');
        }
      } catch (e) {
        return [{ text, hit: false }];
      }
      const parts = [];
      let last = 0;
      let m;
      while ((m = re.exec(text)) !== null) {
        if (m.index > last) parts.push({ text: text.slice(last, m.index), hit: false });
        if (m[0]) parts.push({ text: m[0], hit: true });
        last = m.index + m[0].length;
        if (!m[0]) re.lastIndex += 1;
      }
      if (last < text.length) parts.push({ text: text.slice(last), hit: false });
      return parts;
    },

    /* ---- search ---- */
    async runSearch(record = true) {
      const q = this.query.trim();
      if (!q) { this.clearResults(); return; }
      if (record) this.rememberSearch();
      const request = this._searchRequest = {};
      this.loading = true;
      try {
        const { data } = await axios.get('api/search.json', { params: {
          q,
          case: this.caseSensitive ? 1 : 0,
          word: this.wholeWord ? 1 : 0,
          regex: this.regex ? 1 : 0,
          inc: this.include.trim(),
          exc: this.exclude.trim(),
          noIgnore: this.useExcludeSettings ? 0 : 1,
        } });
        if (this._searchRequest !== request) return;
        if (data && data.ok) {
          this.results = this.filterResults(data);
          this.error = '';
        } else {
          this.results = null;
          this.error = (data && data.error) || 'Search failed';
        }
      } catch (e) {
        if (this._searchRequest !== request) return;
        this.results = null;
        this.error = `Search failed: ${String(e?.message || e)}`;
      } finally {
        if (this._searchRequest === request) this.loading = false;
      }
    },
    /* Replace All across the repo, using the current query + filters
       (VSCode "Replace All" in the Search view). */
    async replaceAll() {
      if (this.$parent?.readOnly !== false) return;
      const q = this.query.trim();
      if (!q) { this.showNotice('Nothing to replace', 'err'); return; }
      this.rememberSearch();
      this.rememberField('replaceQuery', this.replaceQuery);
      // The server implements whole-word by wrapping the literal query in
      // `\b(?:…)\b`. A leading/trailing non-word character (e.g. the `[` and
      // `)` in `[client](../AGENTS.md)`) makes `\b` impossible there, so
      // JavaScript finds 0 matches even though ripgrep lists the files. Send an
      // equivalent regex with boundaries only at word-character ends.
      let searchQuery = q;
      let regex = this.regex;
      let wholeWord = this.wholeWord;
      if (!regex && wholeWord) {
        const escaped = q.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
        const startsWord = /[A-Za-z0-9_]/.test(q[0]);
        const endsWord = /[A-Za-z0-9_]/.test(q[q.length - 1]);
        searchQuery = `${startsWord ? '\\b' : ''}(?:${escaped})${endsWord ? '\\b' : ''}`;
        regex = true;
        wholeWord = false;
      }
      try {
        const { data } = await axios.post('api/search-replace.json', {
          q: searchQuery,
          replace: this.replaceQuery,
          case: this.caseSensitive,
          word: wholeWord,
          regex,
          inc: this.include.trim(),
          exc: this.exclude.trim(),
          noIgnore: !this.useExcludeSettings,
          preserveCase: this.preserveCase,
        });
        if (!data || !data.ok) { this.showNotice((data && data.error) || 'Replace failed', 'err'); return; }
        // Refresh Source Control after files changed on disk. `afterMutation`
        // lives in SourceControl.vue (which owns the git status snapshot);
        // `$parent.SourceControl` is the parent's mounted-child view, whereas
        // `$parent.$refs.SourceControl` would hand back the raw Ref wrapper.
        await this.$parent?.SourceControl?.afterMutation?.();
        await this.runSearch(false);
        const n = data.replacements;
        const f = data.changedFiles;
        this.showNotice(`Replaced ${n} occurrence${n === 1 ? '' : 's'} in ${f} file${f === 1 ? '' : 's'}`, 'ok');
      } catch (e) {
        this.showNotice(`Replace failed: ${String(e?.message || e)}`, 'err');
      }
    },
    /* Search-details toggles (VSCode patternInputWidget buttons). */
    toggleOnlyChangedFiles() {
      this.onlyChangedFiles = !this.onlyChangedFiles;
      this.runSearch(false);
    },
    toggleOnlyOpenEditors() {
      this.onlyOpenEditors = !this.onlyOpenEditors;
      this.runSearch(false);
    },
    toggleUseExcludeSettings() {
      this.useExcludeSettings = !this.useExcludeSettings;
      this.runSearch(false);
    },
    /* Client-side scope filters for "changed files" / "open editors". */
    filterResults(data) {
      let files = data.files || [];
      if (this.onlyChangedFiles) {
        const changed = new Set([...(this.status.staged || []), ...(this.status.changes || [])].map((f) => f.path));
        files = files.filter((f) => changed.has(f.path));
      }
      if (this.onlyOpenEditors) {
        const open = new Set(this.openPaths || []);
        files = files.filter((f) => open.has(f.path));
      }
      if (files === data.files) return data;
      const total = files.reduce((n, f) => n + f.matches.length, 0);
      return { ...data, files, total, fileCount: files.length };
    },
    rememberSearch() {
      this.rememberField('query', { query: this.query.trim(), ...this.searchOptions() });
      for (const field of ['include', 'exclude'])
        this.rememberField(field, this[field].trim());
    },
    rememberField(field, value) {
      const history = this.histories[field];
      history.index = -1;
      history.draft = '';
      value = historyEntry(history.key, value);
      if (!value) return;
      const id = JSON.stringify(value);
      history.entries = [value, ...history.entries.filter(entry => JSON.stringify(entry) !== id)].slice(0, 50);
      try { localStorage.setItem(history.key, JSON.stringify(history.entries)); } catch { /* private mode */ }
    },
    moveHistory(field, step) {
      const history = this.histories[field];
      let next = history.index + step;
      if (history.index === -1 && step === 1) {
        history.draft = field === 'query'
          ? { query: this.query, ...this.searchOptions() } : this[field];
        const latest = history.entries[0];
        // Skip the current search on ArrowUp. ArrowDown returns to the draft.
        if (field === 'query' && latest &&
            Object.keys(latest).every(key => latest[key] === history.draft[key])) next++;
      }
      if (next < -1 || next >= history.entries.length) return;
      history.index = next;
      const entry = next === -1 ? history.draft : history.entries[next];
      if (field === 'query') {
        Object.assign(this, entry);
        this.histories.include.index = this.histories.exclude.index = -1;
        if (this.include || this.exclude || this.onlyOpenEditors || this.onlyChangedFiles || !this.useExcludeSettings)
          this.detailsOpen = true;
      } else {
        this[field] = entry;
      }
      if (field === 'query' || (field !== 'replaceQuery' && this.query.trim())) this.runSearch(false);
    },
    toggleCase() {
      this.caseSensitive = !this.caseSensitive;
      if (this.query.trim()) this.runSearch(false);
    },
    toggleWholeWord() {
      this.wholeWord = !this.wholeWord;
      if (this.query.trim()) this.runSearch(false);
    },
    toggleRegex() {
      this.regex = !this.regex;
      if (this.query.trim()) this.runSearch(false);
    },
    clearResults() {
      this._searchRequest = null;
      this.loading = false;
      this.results = null;
      this.error = '';
      this.collapsed = {};
    },
    toggleViewAsTree() {
      this.viewAsTree = !this.viewAsTree;
    },
    toggleFile(path) {
      this.collapsed = { ...this.collapsed, [path]: !this.collapsed[path] };
    },
    toggleFolder(path) {
      this.collapsed = { ...this.collapsed, [path]: !this.collapsed[path] };
    },
    collapseAll() {
      const next = {};
      const files = (this.results && this.results.files) || [];
      for (const f of files) {
        next[f.path] = true;
        const parts = f.path.split('/');
        for (let i = 1; i < parts.length; i++) next[parts.slice(0, i).join('/')] = true;
      }
      this.collapsed = next;
    },

    /* ---- actions that touch parent-owned editors/status ---- */
    toggleDetails() { this.detailsOpen = !this.detailsOpen; },
    focusPath(path) { this.searchFocusPath = path; },
    showNotice(text, type = 'ok') { this.$parent?.showNotice?.(text, type); },
    openResult(filePath, line) { this.$parent?.openSearchResult?.(filePath, line); },
    /* Open the result set as a search-editor tab. One tab per distinct query:
       re-opening it refreshes and reveals the existing tab. */
    async openEditor() {
      if (this.query.trim() && !this.results) await this.runSearch();
      const p = this.$parent;
      if (!p) return;
      const query = this.query;
      const results = this.results;
      const options = this.searchOptions();
      const q = String(query || '').trim();
      if (!q) return;
      const existing = (p.searchEditors || []).find((e) => String(e.query || '').trim() === q);
      if (existing) {
        p.updateSearchEditor(existing.id, { results, options: options || existing.options || {} });
        p.searchEditorActiveId = existing.id;
      } else {
        const id = `se-${++p.searchEditorSeq}`;
        p.searchEditors = [...p.searchEditors, { id, query, options: options || {}, results }];
        p.searchEditorActiveId = id;
      }
      p.promoteActiveTab?.();
      p.trimOpenEditors?.();
      p.restorePanelForEditor?.();
    },
    /* Search options captured with the search-editor tab, so it can be
       persisted (and re-run on restore) like a real editor. */
    searchOptions() {
      return {
        caseSensitive: this.caseSensitive,
        wholeWord: this.wholeWord,
        regex: this.regex,
        include: this.include,
        exclude: this.exclude,
        useExcludeSettings: this.useExcludeSettings,
        onlyOpenEditors: this.onlyOpenEditors,
        onlyChangedFiles: this.onlyChangedFiles,
      };
    },
  },
});

const {
  query, loading, results, error, viewAsTree, collapsed,
  caseSensitive, wholeWord, regex, include, exclude,
  useExcludeSettings, onlyOpenEditors, onlyChangedFiles,
  replaceOpen, replaceQuery, preserveCase,
  rows, sidebarWidth, baseName, dirName, highlightParts,
  runSearch, replaceAll, toggleOnlyChangedFiles, toggleOnlyOpenEditors,
  toggleUseExcludeSettings, histories, moveHistory,
  toggleCase, toggleWholeWord, toggleRegex, clearResults,
  toggleViewAsTree, toggleFile, toggleFolder, collapseAll,
  toggleDetails, focusPath, openResult, openEditor, detailsOpen,
} = self.globals;
</script>

<style scoped>
/* Official VSCode codicon font (the @font-face lives in server/views/vscode.ejs). */
.codicon {
  font: normal normal normal 24px/1 codicon;
  display: inline-block;
  text-align: center;
  text-transform: none;
  text-rendering: auto;
  font-synthesis: none;
  -webkit-font-smoothing: antialiased;
}
.codicon-search::before { content: "\ea6d"; }
.codicon-refresh::before { content: "\eb37"; }
.codicon-clear-all::before { content: "\eabf"; }
.codicon-new-file::before { content: "\ea7f"; }
.codicon-list-tree::before { content: "\eb86"; }
.codicon-list-flat::before { content: "\eb84"; }
.codicon-collapse-all::before { content: "\eac5"; }
.codicon-chevron-right::before { content: "\eab6"; }
.codicon-chevron-down::before { content: "\eab4"; }
.codicon-case-sensitive::before { content: "\eab1"; }
.codicon-whole-word::before { content: "\eb7e"; }
.codicon-regex::before { content: "\eb38"; }
.codicon-preserve-case::before { content: "\eb2e"; }
.codicon-replace-all::before { content: "\eb3c"; }
.codicon-ellipsis::before { content: "\ea7c"; }
.codicon-edit::before { content: "\ea73"; }
.codicon-open-preview::before { content: "\eb28"; }
.codicon-settings-gear::before { content: "\eb51"; }

.scm-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 8px 12px 6px 16px;
  min-height: 30px;
}
.scm-title { display: flex; align-items: baseline; gap: 8px; font-size: 11px; }
.scm-name { color: #cccccc; font-weight: 700; letter-spacing: .04em; }
.scm-actions { display: flex; gap: 2px; }

/* shared icon button */
.icon-btn {
  background: transparent;
  border: none;
  color: #cccccc;
  width: 22px;
  height: 22px;
  border-radius: 2px;
  cursor: pointer;
  font-size: 14px;
  display: inline-flex;
  align-items: center;
  justify-content: center;
  padding: 0;
}
.icon-btn:hover { background: rgba(255,255,255,0.12); }
.icon-btn.active { color: #ffffff; background: #0e639c; }
.icon-btn .codicon { font-size: 16px; }

.search-view .scm-actions { gap: 2px; }
.search-view .icon-btn.active { color: #ffffff; background: #37373d; }
.search-box { padding: 8px 12px 4px; flex-shrink: 0; }
.search-row { display: flex; align-items: center; gap: 2px; }
.replace-spacer { width: 16px; flex: none; }
.replace-input { padding-right: 52px; }
.search-details-actions { display: flex; justify-content: flex-end; padding-top: 2px; }
.search-details-actions .search-details-toggle { height: 18px; color: #cccccc; }
.search-details-toggle {
  width: 16px; height: 28px; flex: none; padding: 0;
  background: transparent; border: 0; color: #cccccc; cursor: pointer;
  display: inline-flex; align-items: center; justify-content: center;
}
.search-details-toggle .codicon { font-size: 14px; }
.search-details-toggle:hover { color: #ffffff; }
.search-details { padding-top: 2px; }
.sd-label { color: #cccccc; font-size: 11px; padding: 6px 0 4px 1px; }
.sd-field {
  display: flex; align-items: center; gap: 2px; height: 26px;
  background: #313131; border: 1px solid #3c3c3c; border-radius: 2px;
  padding: 0 2px 0 6px;
}
.sd-field:focus-within { border-color: #007fd4; }
.sd-input {
  flex: 1 1 auto; min-width: 0; height: 24px; padding: 0;
  background: transparent; border: 0; outline: none;
  color: #cccccc; font: inherit; font-size: 12px;
}
.sd-input::placeholder { color: #757575; }
.sd-btn {
  width: 20px; height: 20px; flex: none; padding: 0;
  border: 1px solid transparent; border-radius: 2px;
  background: transparent; color: #8c8c8c; cursor: pointer;
  display: inline-flex; align-items: center; justify-content: center;
}
.sd-btn .codicon { font-size: 14px; }
.sd-btn:hover { background: rgba(255, 255, 255, 0.1); color: #ffffff; }
.sd-btn.active { background: rgba(0, 127, 212, 0.2); border-color: #007fd4; color: #ffffff; }
.search-input {
  width: 100%; box-sizing: border-box; height: 28px; padding: 0 82px 0 8px;
  background: #313131; color: #cccccc;
  border: 1px solid #3c3c3c; border-radius: 2px;
  font: inherit; font-size: 12px; outline: none;
}
.search-input:focus { border-color: #007fd4; }
.search-input-wrap { position: relative; flex: 1; min-width: 0; }
.search-options {
  position: absolute; right: 4px; top: 50%; transform: translateY(-50%);
  display: flex; gap: 2px;
}
.search-opt {
  width: 20px; height: 20px; padding: 0; border: 1px solid transparent; border-radius: 2px;
  background: transparent; color: #cccccc; cursor: pointer;
  display: inline-flex; align-items: center; justify-content: center;
}
.search-opt .codicon { font-size: 14px; }
.search-opt:hover { background: rgba(255, 255, 255, 0.12); }
.search-opt.active { background: rgba(0, 127, 212, 0.2); border-color: #007fd4; color: #ffffff; }
.search-summary {
  display: flex; align-items: center; gap: 8px;
  padding: 4px 12px; color: #858585; font-size: 12px; flex-shrink: 0;
}
.search-open-editor { color: #3794ff; cursor: pointer; }
.search-open-editor:hover { text-decoration: underline; }
.search-results { flex: 1; min-height: 0; overflow-y: auto; overflow-x: hidden; padding-bottom: 8px; }
.search-error { padding: 4px 12px; color: #f48771; font-size: 12px; white-space: pre-wrap; }
.sr-folder, .sr-file, .sr-match {
  display: flex; align-items: center; gap: 6px;
  height: 22px; padding-right: 10px; cursor: pointer;
  font-size: 12px; white-space: nowrap;
}
.sr-folder:hover, .sr-file:hover, .sr-match:hover { background: #2a2d2e; }
.sr-chevron { width: 12px; flex-shrink: 0; text-align: center; color: #cccccc; }
.sr-folder-name { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; color: #cccccc; font-weight: 600; }
.sr-file-name { flex-shrink: 0; color: #cccccc; }
.sr-file-dir { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; color: #8a8a8a; }
.sr-count {
  flex-shrink: 0; margin-left: auto;
  min-width: 16px; height: 16px; padding: 0 4px;
  border-radius: 8px; background: #4d4d4d; color: #ffffff;
  font-size: 11px; line-height: 16px; text-align: center;
}
.sr-match { font-family: Menlo, Consolas, monospace; color: #cccccc; }
.sr-line { flex-shrink: 0; min-width: 28px; text-align: right; color: #858585; }
.sr-text { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; }
.sr-text mark { background: rgba(234, 92, 0, 0.33); color: #ffffff; }

.sidebar-empty { padding: 12px 16px; color: #8a8a8a; }
</style>
