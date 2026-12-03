<template>
  <aside class="sidebar explorer-view" :style="{ width: sidebarWidth + 'px' }">
    <div class="scm-header">
      <div class="scm-title"><span class="scm-name">Explorer</span></div>
      <div class="scm-actions">
        <button class="icon-btn" title="Views and More Actions..."><span class="codicon codicon-ellipsis" aria-hidden="true"></span></button>
      </div>
    </div>

    <!-- Open Editors -->
    <div class="ex-section">
      <div class="group-title" @click="openEditorsOpen = !openEditorsOpen">
        <span class="caret" :class="{ collapsed: !openEditorsOpen }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
        <span class="gt-label">Open Editors</span>
        <div class="group-actions" @click.stop>
          <button class="icon-btn" title="New Untitled Text File" @click="newUntitled"><span class="codicon codicon-new-file" aria-hidden="true"></span></button>
          <button class="icon-btn" title="Save All" @click="saveAll"><span class="codicon codicon-save-all" aria-hidden="true"></span></button>
          <button class="icon-btn" title="Close All Editors" @click="closeAll"><span class="codicon codicon-close-all" aria-hidden="true"></span></button>
        </div>
      </div>
      <div v-show="openEditorsOpen" class="file-list">
        <div v-for="tab in editorTabs" :key="tab.kind + ':' + tab.path"
             class="file-item ex-row" :class="{ active: tabActive(tab) }"
             @click="activateTab(tab)">
          <span class="codicon codicon-file ex-icon" aria-hidden="true"></span>
          <span class="file-name" :class="{ preview: tab.kind === 'preview', deleted: tabMissing(tab) }">
            <span class="basename">{{ baseName(tab.path) }}</span>
          </span>
          <button class="icon-btn ex-close" title="Close Editor" @click.stop="closeTab(tab)"><span class="codicon codicon-close" aria-hidden="true"></span></button>
        </div>
        <div v-if="!editorTabs.length" class="ex-empty">No open editors</div>
      </div>
    </div>

    <!-- Workspace folder -->
    <div class="ex-section">
      <div class="group-title" @click="explorerRootOpen = !explorerRootOpen">
        <span class="caret" :class="{ collapsed: !explorerRootOpen }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
        <span class="gt-label ex-root-name">{{ explorerRootName || 'lean' }}</span>
        <div class="group-actions" @click.stop>
          <button class="icon-btn" title="New File..." @click="startNewFile"><span class="codicon codicon-new-file" aria-hidden="true"></span></button>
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
             :class="{ folder: row.dir, active: !row.dir && selected && selected.path === row.path }"
             :style="{ paddingLeft: (8 + row.depth * 8) + 'px' }"
             :title="explorerTitle(row)"
             @click="row.dir ? toggleExplorerDir(row.path) : openExplorerFile(row.path)">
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

<script setup>
import Vue from "../js/vue.js";

const props = defineProps({
  sidebarWidth: Number,
  status: Object,
  editorTabs: Array,
  selected: Object,
  missingPaths: Object,
  refreshKey: Number,
});
const emit = defineEmits([
  'open-file', 'open-created', 'activate-tab', 'close-tab',
  'new-untitled', 'save-all', 'close-all', 'refresh-status', 'notice',
]);

const self = new Vue({
  props,

  data() {
    return {
      explorerRootName: '',
      explorerRootOpen: true,
      openEditorsOpen: true,
      explorerOpen: {},      // folder path -> true when expanded
      explorerData: {},      // dir path -> [{ name, path, dir }]
      explorerLoading: false,
      newFileActive: false,
      newFileDraft: '',
    };
  },

  computed: {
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
    this.loadExplorerDir('');
  },

  watch: {
    /* The parent bumps this after saving an untitled file, so reload the tree
       (root + any expanded folders) to reveal the new path. */
    refreshKey() { this.refreshDirs(); },
  },

  methods: {
    baseName(p) {
      const i = p.lastIndexOf('/');
      return i >= 0 ? p.slice(i + 1) : p;
    },
    tabActive(tab) {
      if (!this.selected) return false;
      return this.selected.path === tab.path &&
        (tab.kind === 'plain' ? !!this.selected.plain : !this.selected.plain);
    },
    tabMissing(tab) {
      return !!(tab && this.missingPaths && this.missingPaths[tab.path]);
    },

    /* ---- lazily loaded tree ---- */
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
      emit('refresh-status');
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
      emit('open-file', { path });
    },
    startNewFile() {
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
        emit('open-created', p);
      } catch (e) {
        emit('notice', String((e && e.message) || e), 'err');
      }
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

    /* ---- Open Editors actions delegated to the parent ---- */
    activateTab(tab) { emit('activate-tab', tab); },
    closeTab(tab) { emit('close-tab', tab); },
    newUntitled() { emit('new-untitled'); },
    saveAll() { emit('save-all'); },
    closeAll() { emit('close-all'); },
  },
});

const {
  explorerRootName, explorerRootOpen, openEditorsOpen, explorerOpen,
  explorerData, explorerLoading, newFileActive, newFileDraft,
  explorerRows, baseName, tabActive, tabMissing,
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
.file-item {
  display: flex;
  align-items: center;
  gap: 8px;
  padding: 2px 12px 2px 22px;
  height: 22px;
  cursor: pointer;
  white-space: nowrap;
  overflow: hidden;
  position: relative;
}
.file-item:hover { background: var(--hover); }
.file-item.active { background: var(--selected); }
.file-name {
  flex: 1;
  min-width: 0;
  overflow: hidden;
  text-overflow: ellipsis;
  white-space: nowrap;
}
.file-name .basename { color: #cccccc; }
.file-name.deleted, .file-name.deleted .basename { text-decoration: line-through; text-decoration-color: #f48771; }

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
.explorer-view .file-item .file-name.preview .basename { font-style: italic; }
.explorer-view .ex-close {
  display: none;
  width: 20px;
  height: 20px;
  padding: 0;
}
.explorer-view .ex-row:hover .ex-close { display: inline-flex; }
.explorer-view .ex-close .codicon { font-size: 14px; }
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
