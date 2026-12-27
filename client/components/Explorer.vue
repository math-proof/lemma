<template>
  <aside class="sidebar explorer-view" :style="{ width: sidebarWidth + 'px' }">
    <div class="scm-header">
      <div class="scm-title"><span class="scm-name">Explorer</span></div>
      <div class="scm-actions">
        <button class="icon-btn" title="Views and More Actions..."><span class="codicon codicon-ellipsis" aria-hidden="true"></span></button>
      </div>
    </div>

    <!-- Open Editors (own SFC; order comes from vscode.vue's editorTabs) -->
    <OpenEditors :read-only="self.$parent?.readOnly !== false" :tabs="editorTabs"
                 :open="openEditorsOpen"
                 :missing-paths="missingPaths"
                 :search-editor-active="searchEditorActive"
                 @toggle-open="toggleOpenEditors"
                 @activate-tab="activateTab"
                 @close-tab="closeTab"
                 @new-untitled="newUntitled"
                 @save-all="saveAll"
                 @close-all="closeAll" />

    <!-- Workspace folder -->
    <div class="ex-section" tabindex="0" @keydown="onTreeKeydown">
      <div class="group-title" :class="{ active: explorerRootFocused }" @click="onExplorerRootClick">
        <span class="caret" :class="{ collapsed: !explorerRootOpen }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
        <span class="gt-label ex-root-name">{{ explorerRootName || 'lean' }}</span>
        <div class="group-actions" @click.stop>
          <button v-if="self.$parent?.readOnly === false" class="icon-btn" title="New File..." @click="startNewFile"><span class="codicon codicon-new-file" aria-hidden="true"></span></button>
          <button class="icon-btn" title="Refresh Explorer" @click="refresh"><span class="codicon codicon-refresh" aria-hidden="true"></span></button>
          <button class="icon-btn" title="Collapse Folders in Explorer" @click="collapseExplorerFolders"><span class="codicon codicon-collapse-all" aria-hidden="true"></span></button>
        </div>
      </div>
      <div v-show="explorerRootOpen" class="file-list ex-tree">
        <div v-if="newFileActive" class="ex-row ex-new-row" :style="{ paddingLeft: '8px' }">
          <span class="caret leaf"></span>
          <span class="codicon codicon-file ex-icon" aria-hidden="true"></span>
          <input class="ex-new-input" v-model="newFileDraft" spellcheck="false" placeholder="File name"
                 @keydown.enter.prevent="createNewFile" @keydown.esc.prevent="cancelNewFile"
                 @blur="cancelNewFile" />
        </div>
        <div v-for="row in explorerRows" :key="row.path" class="ex-row"
            :class="{ folder: row.dir, active: !explorerRootFocused && (row.path === explorerFocusPath || (!explorerFocusPath && !row.dir && selected && selected.path === row.path)) }"
             :style="{ paddingLeft: (8 + row.depth * 8) + 'px' }"
             :title="explorerTitle(row)"
             @click="onExplorerRowClick(row)"
             @dblclick="onExplorerRowDblClick(row)">
          <span v-if="row.dir" class="caret" :class="{ collapsed: !explorerOpen[row.path] }">
            <svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg>
          </span>
          <span v-else class="codicon codicon-file ex-icon" aria-hidden="true"></span>
          <span class="ex-name" :class="explorerStatusClass(row)">{{ row.name }}</span>
        </div>
        <div v-if="!explorerRows.length" class="ex-empty">{{ explorerLoading ? 'Loading…' : 'No files' }}</div>
      </div>
    </div>
  </aside>
</template>

<script>
/* Activity-bar entry contributed by this view (rendered generically by vscode.vue). */
export const activity = {
  id: 'explorer',
  title: 'Explorer (Ctrl+Shift+E)',
  icon: 'codicon-files',
};
</script>

<script setup>
import Vue from "../js/vue.js";
import axios from "axios";
import OpenEditors from "./OpenEditors.vue";

const props = defineProps({
});

const self = new Vue({
  props,

  data() {
    return {
      explorerRootName: '',
      explorerRootOpen: true,
      explorerOpen: {},      // folder path -> true when expanded
      explorerFocusPath: '', // row selected/focused in the tree (for Delete)
      explorerRootFocused: false, // the project-root header (lean) has arrow focus
      explorerData: {},      // dir path -> [{ name, path, dir }]
      explorerLoading: false,
      newFileActive: false,
      newFileDraft: '',
    };
  },

  computed: {
    /* Sidebar width is parent-owned UI state; read it directly (reactive). */
    sidebarWidth() {
      return this.$parent?.sidebarWidth ?? 260;
    },
    /* Active editor file; owned by vscode.vue and read through $parent. */
    selected() {
      return this.$parent?.selected ?? null;
    },
    /* Git status snapshot; owned by SourceControl and exposed by vscode.vue. */
    status() {
      return this.$parent?.currentStatus ?? null;
    },
    /* Open editor tabs, rendered here as the Open Editors section. The tab
       model stays in vscode.vue (it owns the tab strip and editor state). */
    editorTabs() {
      return this.$parent?.editorTabs ?? [];
    },
    /* Open-editor paths deleted on disk; vscode.vue owns and refreshes it. */
    missingPaths() {
      return this.$parent?.missingPaths ?? {};
    },
    /* Open Editors section expanded; persisted by vscode.vue as a setting. */
    openEditorsOpen() {
      return this.$parent?.openEditorsOpen ?? false;
    },
    /* Whether a search editor tab is the active editor. */
    searchEditorActive() {
      return this.$parent?.searchEditorActive ?? false;
    },
    /* Explorer tree: flatten the lazily loaded folders into visible rows. */
    explorerRows() {
      const rows = [];
      const walk = (dir, depth) => {
        for (const e of (this.explorerData[dir] || [])) {
          rows.push({ name: e.name, path: e.path, dir: e.dir, ignored: !!e.ignored, depth });
          if (e.dir && this.explorerOpen[e.path]) walk(e.path, depth + 1);
        }
      };
      walk('', 0);
      return rows;
    },
    /* path -> git status class, used to color Explorer entries like VSCode. */
    explorerStatuses() {
      const m = {};
      for (const f of ((this.status && this.status.staged) || [])) m[f.path] = 'status-staged';
      for (const f of ((this.status && this.status.changes) || [])) {
        m[f.path] = f.untracked ? 'status-untracked' : (m[f.path] ? 'status-staged' : 'status-modified');
      }
      return m;
    },
    /* Folder path -> aggregated status of changed files underneath.
       VSCode tints such folders ("Contains emphasized items"). */
    dirStatuses() {
      const m = {};
      const add = (p, kind) => {
        let i = p.lastIndexOf('/');
        while (i > 0) {
          const d = p.slice(0, i);
          if (kind === 'modified' || !m[d]) m[d] = kind;
          i = d.lastIndexOf('/');
        }
      };
      for (const f of ((this.status && this.status.staged) || [])) add(f.path, 'modified');
      for (const f of ((this.status && this.status.changes) || [])) add(f.path, f.untracked ? 'untracked' : 'modified');
      return m;
    },
  },

  mounted() {
    this._rootLoad = this.loadExplorerDir('');
    this._rootLoad.then(() => this.revealSelected());
  },

  watch: {
    /* VSCode-style "Reveal Active File" when the editor selection changes. */
    selected() { this.revealSelected(); },
  },

  methods: {
    /* Expand the active file's ancestors (lazily loading their listings),
       then scroll it into view. Without this the selection was only visible
       in Open Editors unless the user manually expanded every folder. */
    async revealSelected() {
      const path = this.selected && this.selected.path;
      if (!path) return;
      this.explorerRootFocused = false;
      this.explorerFocusPath = path;
      const seq = (this._revealSeq || 0) + 1;
      this._revealSeq = seq;
      const parts = String(path).split('/');
      let dir = '';
      for (let i = 0; i < parts.length - 1; i++) {
        dir = dir ? `${dir}/${parts[i]}` : parts[i];
        if (!this.explorerOpen[dir]) {
          this.explorerOpen = { ...this.explorerOpen, [dir]: true };
        }
        if (!this.explorerData[dir]) await this.loadExplorerDir(dir);
      }
      if (seq !== this._revealSeq) return; // a newer selection superseded this one
      await this.$nextTick();
      this._scrollActiveRow();
    },
    /* Scroll the focused row into view. The tree is a nested flex/overflow
       region, so scroll its container directly (scrollIntoView could move the
       page instead). */
    _scrollActiveRow() {
      const row = this.$el?.querySelector('.ex-tree .ex-row.active');
      const tree = this.$el?.querySelector('.ex-tree');
      if (!row || !tree) return;
      const rr = row.getBoundingClientRect();
      const tr = tree.getBoundingClientRect();
      if (rr.top < tr.top) tree.scrollTop -= (tr.top - rr.top);
      else if (rr.bottom > tr.bottom) tree.scrollTop += (rr.bottom - tr.bottom);
    },
    /* Reveal an arbitrary repo path (terminal folder links): expand its
       ancestors and the folder itself, lazily loading each listing, then
       focus and scroll it — VSCode's "Focus folder in explorer". */
    async revealPath(path) {
      const clean = String(path || '').replace(/^\/+|\/+$/g, '');
      if (!clean) return;
      // The initial root load ends with revealSelected(), which would overwrite
      // the folder focus; wait for it so our focus is applied last.
      if (this._rootLoad) await this._rootLoad;
      this.explorerRootOpen = true;
      this.explorerFocusPath = clean;
      const seq = (this._revealSeq || 0) + 1;
      this._revealSeq = seq;
      const parts = clean.split('/');
      let dir = '';
      for (let i = 0; i < parts.length; i++) {
        dir = dir ? `${dir}/${parts[i]}` : parts[i];
        if (!this.explorerOpen[dir]) {
          this.explorerOpen = { ...this.explorerOpen, [dir]: true };
        }
        if (!this.explorerData[dir]) await this.loadExplorerDir(dir);
      }
      if (seq !== this._revealSeq) return;
      await this.$nextTick();
      this._scrollActiveRow();
    },
    /* ---- lazily loaded tree ---- */
    /* Single click: select the row; for a file also preview its contents in
       the editor without moving focus out of the tree. Folders toggle. */
    onExplorerRowClick(row) {
      this.focusExplorerRow(row.path);
      if (row.dir) this.toggleExplorerDir(row.path);
      else this.previewExplorerFile(row.path);
    },
    onExplorerRowDblClick(row) {
      if (row.dir) return;
      this.openExplorerFile(row.path);
    },
    onExplorerRootClick() {
      this.explorerRootOpen = !this.explorerRootOpen;
      this.focusExplorerRoot();
    },
    focusExplorerRoot() {
      this.explorerRootFocused = true;
      this.explorerFocusPath = '';
      this.$nextTick(() => this.$el?.querySelector('.ex-section')?.focus({ preventScroll: true }));
    },
    focusExplorerRow(path) {
      this.explorerRootFocused = false;
      this.explorerFocusPath = path;
      // Rows are not tab stops; focus the section so Delete and arrows work
      // immediately after a mouse click, including after the root collapses.
      this.$nextTick(() => this.$el?.querySelector('.ex-section')?.focus({ preventScroll: true }));
    },
    /* Delete only (not Backspace) and only when the tree itself has focus. */
    onTreeKeydown(e) {
      if (e.target && e.target.matches && e.target.matches('input, textarea, [contenteditable="true"]')) return;
      if (e.key === 'ArrowUp' || e.key === 'ArrowDown') {
        e.preventDefault();
        this.moveExplorerFocus(e.key === 'ArrowUp' ? -1 : 1);
        return;
      }
      if (e.key === 'ArrowRight') {
        e.preventDefault();
        this.moveExplorerRight();
        return;
      }
      if (e.key === 'ArrowLeft') {
        e.preventDefault();
        this.moveExplorerLeft();
        return;
      }
      if (e.key === 'Enter') {
        e.preventDefault();
        const row = this.explorerRows.find((r) => r.path === this.explorerFocusPath);
        if (row) {
          if (row.dir) this.toggleExplorerDir(row.path);
          else this.openExplorerFile(row.path);
        }
        return;
      }
      if (e.key !== 'Delete') return;
      e.preventDefault();
      this.deleteFocusedRow();
    },
    /* Up/Down over visible (expanded) rows: selection only, no editor switch. */
    moveExplorerFocus(delta) {
      if (!this.explorerRootOpen || (this.explorerRootFocused && delta < 0)) return;
      const rows = this.explorerRows;
      if (!rows.length) return;
      let i = rows.findIndex((r) => r.path === this.explorerFocusPath);
      if (i < 0 && !this.explorerRootFocused && this.selected)
        i = rows.findIndex((r) => !r.dir && r.path === this.selected.path);
      if (i === 0 && delta < 0) return this.focusExplorerRoot();
      const next = i < 0
        ? (delta < 0 ? rows.length - 1 : 0)
        : Math.min(rows.length - 1, Math.max(0, i + delta));
      const row = rows[next];
      if (!row || row.path === this.explorerFocusPath) return;
      this.focusExplorerRow(row.path);
      this.$nextTick(() => this._scrollActiveRow());
    },
    /* VSCode-style Right navigation:
       - collapsed folder → expand it (children stay collapsed);
       - expanded folder → select its first visible child;
       - file → no move. */
    async moveExplorerRight() {
      if (this.explorerRootFocused) {
        if (!this.explorerRootOpen) {
          this.explorerRootOpen = true;
          return;
        }
        const first = this.explorerRows[0];
        if (first) this.focusExplorerRow(first.path);
        return;
      }
      const rows = this.explorerRows;
      if (!rows.length) return;
      let path = this.explorerFocusPath;
      let i = rows.findIndex((r) => r.path === path);
      if (i < 0 && this.selected) {
        path = this.selected.path;
        i = rows.findIndex((r) => r.path === path);
      }
      if (i < 0) return;
      const row = rows[i];
      if (!row.dir) return;
      if (!this.explorerOpen[row.path]) {
        this.explorerOpen = { ...this.explorerOpen, [row.path]: true };
        const pending = this.explorerData[row.path]
          ? null
          : this.loadExplorerDir(row.path);
        if (pending) await pending;
        await this.$nextTick();
        this._scrollActiveRow();
        return;
      }
      const child = this.explorerRows[i + 1];
      if (!child || !child.path.startsWith(row.path + '/')) return;
      this.focusExplorerRow(child.path);
      this.$nextTick(() => this._scrollActiveRow());
    },
    /* VSCode-style Left navigation:
       - file or collapsed folder → select its parent folder;
       - expanded folder → collapse it while keeping it selected.
       So on a file: 1st Left selects the parent, 2nd collapses it,
       3rd selects the grandparent, 4th collapses that, and so on. */
    moveExplorerLeft() {
      if (this.explorerRootFocused) {
        if (this.explorerRootOpen) this.explorerRootOpen = false;
        return;
      }
      const rows = this.explorerRows;
      if (!rows.length) return;
      let path = this.explorerFocusPath;
      let row = rows.find((r) => r.path === path);
      if (!row && this.selected) {
        path = this.selected.path;
        row = rows.find((r) => r.path === path);
      }
      if (!row) return;
      if (row.dir && this.explorerOpen[row.path]) {
        this.toggleExplorerDir(row.path);
        return;
      }
      let parentPath = path;
      while (true) {
        const slash = parentPath.lastIndexOf('/');
        if (slash <= 0) {
          this.focusExplorerRoot();
          return;
        }
        parentPath = parentPath.slice(0, slash);
        if (rows.some((r) => r.path === parentPath && r.dir)) {
          this.focusExplorerRow(parentPath);
          this.$nextTick(() => this._scrollActiveRow());
          return;
        }
      }
    },
    /* Delete key on the focused Explorer row. Mirrors VSCode's permanent
       delete confirmation; the actual removal is a server operation. */
    async deleteFocusedRow() {
      if (this.$parent?.readOnly !== false) return;
      const path = this.explorerFocusPath;
      if (!path) return;
      const row = this.explorerRows.find((r) => r.path === path);
      if (!row) return;
      const name = row.name || path.split('/').pop();
      const subject = row.dir ? `'${name}' and its contents` : `'${name}'`;
      if (!window.confirm(`Are you sure you want to permanently delete ${subject}?\n\nThis action is irreversible!`)) return;
      try {
        const { data } = await axios.post('api/explorer/delete', { path });
        if (!data || !data.ok) {
          this.$parent?.showNotice?.((data && data.error) || 'delete failed', 'err');
          return;
        }
        // Drop expansion/loading state for the removed subtree.
        const open = { ...this.explorerOpen };
        for (const key of Object.keys(open)) {
          if (key === path || key.startsWith(path + '/')) delete open[key];
        }
        this.explorerOpen = open;
        this.explorerFocusPath = '';
        await this.refreshDirs();
        this.$parent?.loadStatus?.();
        this.$parent?.showNotice?.(`Deleted ${name}`, 'ok');
      } catch (err) {
        this.$parent?.showNotice?.(`delete failed: ${String(err?.message || err)}`, 'err');
      }
    },
    loadExplorerDir(dir = '') {
      this.explorerLoading = true;
      return axios.get('api/explorer.json', { params: { dir } })
        .then(({ data }) => {
          if (!data || !data.ok) return;
          this.explorerData = { ...this.explorerData, [dir]: data.entries || [] };
          if (data.rootName) this.explorerRootName = data.rootName;
        })
        .catch(() => { /* keep the last listing */ })
        .finally(() => { this.explorerLoading = false; });
    },
    toggleExplorerDir(path) {
      if (this.explorerOpen[path]) {
        this.explorerOpen = { ...this.explorerOpen, [path]: false };
        return;
      }
      this.explorerOpen = { ...this.explorerOpen, [path]: true };
      if (!this.explorerData[path]) this.loadExplorerDir(path);
    },
    collapseExplorerFolders() {
      this.explorerOpen = {};
    },
    async refresh() {
      await this.refreshDirs();
      this.$parent?.loadStatus?.();
    },
    /* Reload the root listing and every currently expanded folder. */
    refreshDirs() {
      const expanded = Object.keys(this.explorerOpen).filter((p) => this.explorerOpen[p]);
      this.explorerData = {};
      const pending = [this.loadExplorerDir('')];
      for (const d of expanded) pending.push(this.loadExplorerDir(d));
      return Promise.all(pending);
    },
    openExplorerFile(path) {
      this.$parent?.openFileForEdit({ path });
    },
    /* Click-preview: render the file but keep keyboard focus in the tree. */
    previewExplorerFile(path) {
      const p = this.$parent;
      if (!path || !p) return;
      if (p.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
      p.restorePanelForEditor();
      p.openPlainTab(path, 0, null, false);
    },
    toggleOpenEditors(open) {
      if (this.$parent) this.$parent.openEditorsOpen = open;
    },
    startNewFile() {
      if (this.$parent?.readOnly !== false) return;
      this.newFileActive = true;
      this.newFileDraft = '';
      this.$nextTick(() => {
        const el = this.$el.querySelector('.ex-new-input');
        if (el) el.focus();
      });
    },
    cancelNewFile() {
      this.newFileActive = false;
      this.newFileDraft = '';
    },
    async createNewFile() {
      if (this.$parent?.readOnly !== false) return;
      const p = this.newFileDraft.trim().replace(/^\.?\//, '');
      if (!p) { this.cancelNewFile(); return; }
      this.newFileActive = false;
      try {
        const { data } = await axios.post('api/git/write', { path: p, content: '' });
        if (!data || !data.ok) throw new Error((data && data.error) || 'create failed');
        const parent = p.includes('/') ? p.slice(0, p.lastIndexOf('/')) : '';
        await this.loadExplorerDir('');
        if (parent) {
          this.explorerOpen = { ...this.explorerOpen, [parent]: true };
          await this.loadExplorerDir(parent);
        }
        this.openCreatedFile(p);
      } catch (e) {
        this.$parent?.showNotice?.(String((e && e.message) || e), 'err');
      }
    },
    /* Created from the Explorer's New File input: open it without a prompt. */
    openCreatedFile(path) {
      const p = this.$parent;
      if (!p) return;
      p.restorePanelForEditor();
      return p.openPlainTab(path);
    },
    explorerStatusClass(row) {
      if (!row) return '';
      // Git-ignored paths are grey; changed files/folders get their git color.
      if (row.ignored) return 'status-ignored';
      if (row.dir) {
        const s = this.dirStatuses[row.path];
        return s === 'modified' ? 'status-modified' : (s === 'untracked' ? 'status-untracked' : '');
      }
      return this.explorerStatuses[row.path] || '';
    },
    /* VSCode explorer tooltip: home-relative path; folders with changes append the
       decoration tooltip, joined with " • " (space, U+2022, space) as VSCode does. */
    explorerTitle(row) {
      const root = ((this.status && this.status.root) || '').replace(/^\/home\/[^/]+/, '~');
      const abs = root ? `${root}/${row.path}` : row.path;
      if (row.dir && this.dirStatuses[row.path]) return `${abs} \u2022 Contains emphasized items`;
      return abs;
    },

    /* ---- Open Editors actions ---- */
    activateTab(tab) { this.$parent?.activateTab?.(tab); },
    /* Tab closing is implemented by OpenEditorTabs.vue (mounted alongside the
       tabs it renders); the Open Editors × routes there. */
    closeTab(tab) { this.$parent?.OpenEditorTabs?.closeTab?.(tab); },
    newUntitled() {
      this.$parent?.newUntitled?.();
    },
    saveAll() { this.$parent?.saveFile?.(); },
    closeAll() {
      const p = this.$parent;
      if (!p) return;
      if (p.isDirty && !confirm('You have unsaved changes. Close all editors?')) return;
      p.stashUntitled();
      p.previewTab = null;
      p.plainTabs = [];
      p.tabOrder = [];
      p.searchEditors = [];
      p.searchEditorActiveId = null;
      p.pinnedPath = null;
      p.selected = null;
      p.diff = null;
      p.diffLoading = false;
      p.plainText = '';
      p.plainOriginal = '';
      p.edits = {};
      p.expandedFolds = {};
    },
  },
});

const {
  explorerRootName, explorerRootOpen, explorerRootFocused, explorerOpen,
  explorerData, explorerLoading, newFileActive, newFileDraft, explorerFocusPath,
  explorerRows, sidebarWidth, selected, editorTabs, status, missingPaths,
  openEditorsOpen, toggleOpenEditors, searchEditorActive,
  focusExplorerRow, onExplorerRootClick, onExplorerRowClick, onExplorerRowDblClick, onTreeKeydown,
  moveExplorerRight, moveExplorerLeft, deleteFocusedRow, revealPath,
  toggleExplorerDir, collapseExplorerFolders, refresh, openExplorerFile,
  startNewFile, cancelNewFile, createNewFile, explorerStatusClass, explorerTitle,
  activateTab, closeTab, newUntitled, saveAll, closeAll,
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
.codicon-file::before { content: "\ea7b"; }
.codicon-new-file::before { content: "\ea7f"; }
.codicon-save-all::before { content: "\eb49"; }
.codicon-close-all::before { content: "\eac1"; }
.codicon-close::before { content: "\ea76"; }
.codicon-refresh::before { content: "\eb37"; }
.codicon-collapse-all::before { content: "\eac5"; }
.codicon-ellipsis::before { content: "\ea7c"; }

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

/* shared group header / rows */
.group-title {
  display: flex;
  align-items: center;
  gap: 6px;
  padding: 4px 12px 4px 12px;
  font-size: 11px;
  font-weight: 700;
  letter-spacing: .04em;
  color: #cccccc;
  cursor: pointer;
  user-select: none;
  position: relative;
}
.group-title:hover { background: #2a2d2e; }
.group-title.active { background: #37373d; }
.ex-section { outline: none; }
.caret {
  display: inline-flex;
  align-items: center;
  justify-content: center;
  width: 14px;
  height: 16px;
  flex-shrink: 0;
  color: #cccccc;
}
.caret svg { transition: transform 0.1s ease; }
.caret.collapsed svg { transform: rotate(-90deg); }
.gt-label { flex: 0 0 auto; }
.group-actions {
  margin-left: auto;
  display: flex;
  gap: 2px;
  opacity: 0;
  transition: opacity .12s;
}
.group-title:hover .group-actions { opacity: 1; }

.file-list { font-size: 13px; }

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

/* ---------- Explorer (VSCode file tree) ---------- */
.explorer-view .ex-section { flex: 0 0 auto; display: flex; flex-direction: column; min-height: 0; }
/* The workspace tree takes the remaining height and scrolls, so long folders
   (e.g. client/components with 45 files) are reachable all the way down. */
.explorer-view .ex-section:last-child { flex: 1 1 auto; }
.explorer-view .ex-root-name {
  overflow: hidden; text-overflow: ellipsis; white-space: nowrap;
}
.explorer-view .ex-tree {
  flex: 1 1 auto;
  min-height: 0;
  overflow-y: auto;
  overflow-x: hidden;
  padding-bottom: 8px;
  outline: none; /* tree receives focus for keyboard Delete */
}
.explorer-view .ex-row {
  height: 22px;
  display: flex;
  align-items: center;
  gap: 3px;
  padding-right: 8px;
  cursor: pointer;
  user-select: none;
  white-space: nowrap;
}
.explorer-view .ex-row:hover { background: #2a2d2e; }
.explorer-view .ex-row.active { background: #37373d; }
.explorer-view .ex-row .caret {
  width: 16px;
  flex: none;
  display: inline-flex;
  align-items: center;
  justify-content: center;
  color: #c5c5c5;
}
.explorer-view .ex-row .caret svg { transition: transform .1s; }
.explorer-view .ex-row .caret.collapsed svg { transform: rotate(-90deg); }
.explorer-view .ex-row .caret.leaf { visibility: hidden; }
.explorer-view .ex-icon { font-size: 16px; flex: none; color: #c5c5c5; }
.explorer-view .ex-name {
  flex: 1;
  min-width: 0;
  font-size: 13px;
  color: #cccccc;
  overflow: hidden;
  text-overflow: ellipsis;
}
.explorer-view .ex-name.status-modified { color: #e2c08d; }
.explorer-view .ex-name.status-untracked,
.explorer-view .ex-name.status-staged { color: #73c991; }
.explorer-view .ex-name.status-ignored { color: #8c8c8c; }
.explorer-view .ex-empty {
  padding: 4px 12px;
  font-size: 12px;
  color: #8c8c8c;
}
.explorer-view .ex-new-row { background: #2a2d2e; }
.explorer-view .ex-new-input {
  flex: 1;
  min-width: 0;
  background: #3c3c3c;
  border: 1px solid #007fd4;
  color: #cccccc;
  font-size: 13px;
  padding: 1px 4px;
  outline: none;
}
</style>
