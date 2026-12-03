<template>
  <aside class="sidebar" :style="{ width: sidebarWidth + 'px' }">
    <div class="scm-header">
      <div class="scm-title"><span class="scm-name">Source Control</span></div>
      <div class="scm-actions">
        <button class="icon-btn" :class="{ active: viewAsTree }" :title="viewAsTree ? 'View as List' : 'View as Tree'" @click="toggleViewAsTree"><span class="codicon" :class="viewAsTree ? 'codicon-list-flat' : 'codicon-list-tree'" aria-hidden="true"></span></button>
        <button class="icon-btn" title="Commit" @click="doCommit()">✓</button>
        <button class="icon-btn" title="Refresh" @click="refresh">↻</button>
        <button class="icon-btn" title="Views and More Actions...">⋯</button>
      </div>
    </div>

    <div class="commit-box">
      <div class="commit-input-wrap">
        <textarea
          :value="commitMessage" rows="1"
          :placeholder="commitPlaceholder"
          @input="onCommitInput"
          @keydown.ctrl.enter.prevent="doCommit()"
          @keydown.meta.enter.prevent="doCommit()"
        ></textarea>
        <button class="gen-msg-btn" title="Generate Commit Message" @click="generateMessage">✦</button>
      </div>
      <div
        v-if="status.ahead > 0 && !hasChanges"
        class="commit-row"
        :class="{ 'row-syncing': syncing }"
        :title="syncing ? 'Synchronizing Changes...' : syncTooltip"
      >
        <button class="commit-btn sync-btn" :disabled="syncing" @click="syncChanges()">
          <svg class="sync-icon" :class="{ spinning: syncing }" viewBox="0 0 16 16" width="13" height="13" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
            <path d="M2.5 8a5.5 5.5 0 0 1 9.4-3.9L14 6"/><path d="M14 2.5V6h-3.5"/>
            <path d="M13.5 8a5.5 5.5 0 0 1-9.4 3.9L2 10"/><path d="M2 13.5V10h3.5"/>
          </svg>
          Sync Changes {{ status.ahead }} <span class="sync-arrow">↑</span>
        </button>
      </div>
      <div v-else class="commit-row" :class="{ 'row-disabled': !hasChanges }">
        <button class="commit-btn" :disabled="!hasChanges" :title="commitTooltip" @click="doCommit()">✓ Commit</button>
        <div class="commit-dropdown">
          <button class="commit-more" :class="{ open: menuOpen }" @click.stop="menuOpen = !menuOpen" title="More Actions">⌄</button>
          <div v-if="menuOpen" class="commit-menu" @click.stop>
            <div class="menu-item" @click="doCommit('commit')">Commit</div>
            <div class="menu-item" @click="doCommit('amend')">Commit (Amend)</div>
            <div class="menu-item" @click="doCommit('push')">Commit &amp; Push</div>
            <div class="menu-item" @click="doCommit('sync')">Commit &amp; Sync</div>
          </div>
        </div>
      </div>
    </div>

    <div class="groups">
      <!-- STAGED CHANGES -->
      <div v-if="status.staged.length" class="group">
        <div class="group-title" @click="toggleStagedOpen">
          <span class="caret" :class="{ collapsed: !stagedOpen }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
          <span class="gt-label">Staged Changes</span>
          <div class="group-actions" @click.stop>
            <button class="icon-btn" title="Unstage All Changes" @click="unstageAll()">−</button>
          </div>
          <span class="gt-count">{{ status.staged.length }}</span>
        </div>
        <div v-show="stagedOpen" class="file-list">
          <template v-if="!viewAsTree">
            <div
              v-for="f in status.staged" :key="'s:' + f.path"
              class="file-item" :class="{ active: isSelected(f.path, true) }"
              @click="selectFile(f, true)"
            >
              <span class="file-name" :class="{ deleted: f.x === 'D' }">
                <span class="basename">{{ baseName(f.path) }}</span>
                <span class="dirname">{{ dirName(f.path) }}</span>
              </span>
              <div class="file-actions" @click.stop>
                <button class="icon-btn" title="Open File" @click="openFileForEdit(f)">
                  <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6.5 4.5H4.4c-.77 0-1.4.63-1.4 1.4v7.2c0 .77.63 1.4 1.4 1.4h7.2c.77 0 1.4-.63 1.4-1.4V9"/><path d="M6.6 7.1c0-2.1 1.5-3.4 3.8-3.4"/><path d="M8.7 1.9l2.4 1.8-2.4 1.8"/></svg>
                </button>
                <button class="icon-btn" title="Unstage Changes" @click="unstageFile(f)">−</button>
              </div>
              <span class="status" :class="'s-' + (f.x || 'M')" :title="statusTitle(f)">{{ f.x || 'M' }}</span>
            </div>
          </template>
          <template v-else>
            <template v-for="row in stagedRows" :key="'st:' + (row.kind === 'folder' ? row.path : row.file.path)">
              <div v-if="row.kind === 'folder'" class="tree-folder"
                   :style="{ paddingLeft: (row.depth * 12 + 8) + 'px' }"
                   @click="toggleFolder(row.path)">
                <span class="caret" :class="{ collapsed: !row.open }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
                <span class="folder-name">{{ row.name }}</span>
              </div>
              <div v-else class="file-item" :class="{ active: isSelected(row.file.path, true) }"
                   :style="{ paddingLeft: (row.depth * 12 + 22) + 'px' }"
                   @click="selectFile(row.file, true)">
                <span class="file-name" :class="{ deleted: row.file.x === 'D' }">
                  <span class="basename">{{ baseName(row.file.path) }}</span>
                </span>
                <div class="file-actions" @click.stop>
                  <button class="icon-btn" title="Open File" @click="openFileForEdit(row.file)">
                    <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6.5 4.5H4.4c-.77 0-1.4.63-1.4 1.4v7.2c0 .77.63 1.4 1.4 1.4h7.2c.77 0 1.4-.63 1.4-1.4V9"/><path d="M6.6 7.1c0-2.1 1.5-3.4 3.8-3.4"/><path d="M8.7 1.9l2.4 1.8-2.4 1.8"/></svg>
                  </button>
                  <button class="icon-btn" title="Unstage Changes" @click="unstageFile(row.file)">−</button>
                </div>
                <span class="status" :class="'s-' + (row.file.x || 'M')" :title="statusTitle(row.file)">{{ row.file.x || 'M' }}</span>
              </div>
            </template>
          </template>
        </div>
      </div>

      <!-- CHANGES (hidden entirely when the working tree is clean) -->
      <div v-if="status.changes.length" class="group">
        <div class="group-title" @click="toggleChangesOpen">
          <span class="caret" :class="{ collapsed: !changesOpen }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
          <span class="gt-label">Changes</span>
          <div class="group-actions" @click.stop>
            <button class="icon-btn" title="Stage All Changes" @click="stageAll()">＋</button>
            <button class="icon-btn" title="Discard All Changes" @click="discardAll()">↶</button>
          </div>
          <span class="gt-count">{{ status.changes.length }}</span>
        </div>
        <div v-show="changesOpen" class="file-list">
          <div v-if="!status.changes.length" class="file-item empty">no changes</div>
          <template v-else-if="!viewAsTree">
            <div
              v-for="f in status.changes" :key="'c:' + f.path"
              class="file-item" :class="{ active: isSelected(f.path, false) }"
              @click="selectFile(f, false)"
            >
              <span class="file-name" :class="{ deleted: f.y === 'D' }">
                <span class="basename">{{ baseName(f.path) }}</span>
                <span class="dirname">{{ dirName(f.path) }}</span>
              </span>
              <div class="file-actions" @click.stop>
                <button class="icon-btn" title="Open File" @click="openFileForEdit(f)">
                  <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6.5 4.5H4.4c-.77 0-1.4.63-1.4 1.4v7.2c0 .77.63 1.4 1.4 1.4h7.2c.77 0 1.4-.63 1.4-1.4V9"/><path d="M6.6 7.1c0-2.1 1.5-3.4 3.8-3.4"/><path d="M8.7 1.9l2.4 1.8-2.4 1.8"/></svg>
                </button>
                <button class="icon-btn" title="Discard Changes" @click="discardFile(f)">↶</button>
                <button class="icon-btn" title="Stage Changes" @click="stageFile(f)">＋</button>
              </div>
              <span class="status" :class="statusClass(f)" :title="statusTitle(f)">{{ statusGlyph(f) }}</span>
            </div>
          </template>
          <template v-else>
            <template v-for="row in changesRows" :key="'ch:' + (row.kind === 'folder' ? row.path : row.file.path)">
              <div v-if="row.kind === 'folder'" class="tree-folder"
                   :style="{ paddingLeft: (row.depth * 12 + 8) + 'px' }"
                   :title="folderTitle(row.path)"
                   @click="toggleFolder(row.path)">
                <span class="caret" :class="{ collapsed: !row.open }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
                <span class="folder-name">{{ row.name }}</span>
                <div class="file-actions folder-actions" @click.stop>
                  <button class="icon-btn" title="Discard Changes" @click="discardFolder(row.path)">↶</button>
                  <button class="icon-btn" title="Stage Changes" @click="stageFolder(row.path)">＋</button>
                </div>
                <span class="folder-status-dot" :class="folderStatusClass(row.path)"
                      :title="folderTitle(row.path)" aria-hidden="true"></span>
              </div>
              <div v-else class="file-item" :class="{ active: isSelected(row.file.path, false) }"
                   :style="{ paddingLeft: (row.depth * 12 + 22) + 'px' }"
                   @click="selectFile(row.file, false)">
                <span class="file-name" :class="{ deleted: row.file.y === 'D' }">
                  <span class="basename">{{ baseName(row.file.path) }}</span>
                </span>
                <div class="file-actions" @click.stop>
                  <button class="icon-btn" title="Open File" @click="openFileForEdit(row.file)">
                    <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6.5 4.5H4.4c-.77 0-1.4.63-1.4 1.4v7.2c0 .77.63 1.4 1.4 1.4h7.2c.77 0 1.4-.63 1.4-1.4V9"/><path d="M6.6 7.1c0-2.1 1.5-3.4 3.8-3.4"/><path d="M8.7 1.9l2.4 1.8-2.4 1.8"/></svg>
                  </button>
                  <button class="icon-btn" title="Discard Changes" @click="discardFile(row.file)">↶</button>
                  <button class="icon-btn" title="Stage Changes" @click="stageFile(row.file)">＋</button>
                </div>
                <span class="status" :class="statusClass(row.file)" :title="statusTitle(row.file)">{{ statusGlyph(row.file) }}</span>
              </div>
            </template>
          </template>
        </div>
      </div>
    </div>
  </aside>
</template>

<script>
/* Activity-bar entry contributed by this view (rendered generically by vscode.vue).
   The badge shows the number of changed files. */
export const activity = {
  id: 'scm',
  title: 'Source Control (Ctrl+Shift+G)',
  icon: 'codicon-source-control',
  badge: true,
};
</script>

<script setup>
import Vue from "../js/vue.js";

const props = defineProps({
  sidebarWidth: Number,
  status: Object,
  selected: Object,
  stagedRows: Array,
  changesRows: Array,
  viewAsTree: Boolean,
  stagedOpen: Boolean,
  changesOpen: Boolean,
  commitMessage: String,
  syncing: Boolean,
});
const emit = defineEmits([
  'select', 'open', 'stage', 'unstage', 'stage-all', 'unstage-all',
  'discard', 'discard-all', 'commit', 'sync', 'refresh', 'generate',
  'toggle-view', 'toggle-folder', 'staged-open', 'changes-open', 'commit-message',
]);

const self = new Vue({
  props,

  data() {
    return {
      menuOpen: false, // commit "More Actions" dropdown
    };
  },

  mounted() {
    // Close the commit dropdown when clicking outside it.
    this._onDocClick = (e) => {
      if (this.menuOpen && !e.target.closest('.commit-dropdown')) this.menuOpen = false;
    };
    document.addEventListener('click', this._onDocClick);
  },

  unmounted() {
    document.removeEventListener('click', this._onDocClick);
  },

  computed: {
    /* Any local changes left to commit? (staged + working tree) */
    hasChanges() {
      return (this.status.staged.length + this.status.changes.length) > 0;
    },
    commitPlaceholder() {
      return `Message (Ctrl+Enter to commit on "${this.status.branch || 'branch'}")`;
    },
    /* VSCode tooltip for the commit button: Commit Changes on "branch". */
    commitTooltip() {
      return this.status.branch
        ? `Commit Changes on "${this.status.branch}"`
        : 'Commit Changes';
    },
    /* Rest tooltip for the "Sync Changes" button (becomes "Synchronizing Changes..." mid-flight). */
    syncTooltip() {
      const n = this.status.ahead || 0;
      const upstream = this.status.upstream || `origin/${this.status.branch}`;
      return n > 0 ? `Push ${n} commits to ${upstream}` : 'Sync Changes';
    },
  },

  methods: {
    /* ---- helpers ---- */
    statusGlyph(f) {
      // In the Changes group we show the WORKTREE status (f.y); a file that
      // is also staged (e.g. "MD") must still render its worktree deletion here.
      return f.untracked ? 'U' : (f.y || 'M');
    },
    statusClass(f) {
      return f.untracked ? 's-untracked' : ('s-' + (this.statusGlyph(f) || 'M'));
    },
    /* Tooltip for the trailing status letter, e.g. "~/github/lean/server/vscode.js•modified". */
    absolutePath(p) {
      const root = (this.status && this.status.root) || '';
      const home = root ? root.replace(/^\/(?:home|Users)\/[^/]+/, '~') : '';
      return home ? `${home}/${p}` : p;
    },
    statusTitle(f) {
      if (!f) return '';
      return `${this.absolutePath(f.path)}•${f.label || 'modified'}`;
    },
    /* Files directly/indirectly below a folder row. The tree may compress
       single-child chains, so always test the real path prefix. */
    filesUnderFolder(path) {
      const prefix = String(path || '').replace(/\/$/, '') + '/';
      return ((this.status && this.status.changes) || [])
        .filter((f) => String(f.path || '').startsWith(prefix));
    },
    folderStatusClass(path) {
      const files = this.filesUnderFolder(path);
      return { modified: files.some((f) => !f.untracked), untracked: files.every((f) => f.untracked) };
    },
    folderTitle(path) {
      return `${this.absolutePath(path)}•Contains emphasized items`;
    },
    baseName(p) {
      const i = p.lastIndexOf('/');
      return i >= 0 ? p.slice(i + 1) : p;
    },
    dirName(p) {
      const i = p.lastIndexOf('/');
      return i >= 0 ? p.slice(0, i) : '';
    },
    isSelected(path, staged) {
      return this.selected?.path === path && this.selected?.staged === staged;
    },

    /* ---- user actions (delegated to the parent via events) ---- */
    toggleViewAsTree() { emit('toggle-view'); },
    toggleStagedOpen() { emit('staged-open', !this.stagedOpen); },
    toggleChangesOpen() { emit('changes-open', !this.changesOpen); },
    toggleFolder(path) { emit('toggle-folder', path); },
    onCommitInput(e) { emit('commit-message', e.target.value); },
    selectFile(f, staged) { emit('select', f, staged); },
    openFileForEdit(f) { emit('open', f); },
    stageFile(f) { emit('stage', f); },
    stageFolder(path) { emit('stage', { path, directory: true }); },
    unstageFile(f) { emit('unstage', f); },
    stageAll() { emit('stage-all'); },
    unstageAll() { emit('unstage-all'); },
    discardFile(f) { emit('discard', f); },
    discardFolder(path) { emit('discard', { path, directory: true }); },
    discardAll() { emit('discard-all'); },
    generateMessage() { emit('generate'); },
    syncChanges() { emit('sync'); },
    refresh() { emit('refresh'); },
    doCommit(mode = 'commit') {
      this.menuOpen = false;
      emit('commit', mode);
    },
  },
});

const {
  menuOpen, hasChanges, commitPlaceholder, commitTooltip, syncTooltip,
  statusGlyph, statusClass, statusTitle, absolutePath, folderStatusClass, folderTitle,
  baseName, dirName, isSelected,
  toggleViewAsTree, toggleStagedOpen, toggleChangesOpen, toggleFolder,
  onCommitInput, selectFile, openFileForEdit, stageFile, stageFolder, unstageFile,
  stageAll, unstageAll, discardFile, discardFolder, discardAll, generateMessage,
  syncChanges, refresh, doCommit,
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
.codicon-list-tree::before { content: "\eb86"; }
.codicon-list-flat::before { content: "\eb84"; }

.scm-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 8px 12px 6px 16px;
  min-height: 30px;
}
.scm-title { display: flex; align-items: baseline; gap: 8px; font-size: 11px; }
.scm-name { color: #cccccc; font-weight: 700; letter-spacing: .04em; }
.scm-repo { color: #858585; font-size: 11px; }
.scm-badge {
  background: #4d4d4d;
  color: #cccccc;
  border-radius: 10px;
  padding: 0 6px;
  font-size: 11px;
  line-height: 16px;
}
.scm-actions { display: flex; gap: 2px; }

/* commit box */
.commit-box { padding: 4px 12px 8px; display: flex; flex-direction: column; gap: 6px; }
.commit-box textarea {
  width: 100%;
  box-sizing: border-box;
  resize: none;
  min-height: 26px;
  background: #3c3c3c;
  color: #cccccc;
  border: 1px solid #3c3c3c;
  border-radius: 2px;
  padding: 4px 6px;
  font-family: inherit;
  font-size: 13px;
  outline: none;
}
.commit-box textarea:focus { border-color: #007acc; }
.commit-box textarea::placeholder { color: #858585; }
.commit-input-wrap { position: relative; }
.commit-input-wrap textarea {
  padding-right: 30px;
  /* Scroll stays possible (wheel/keys) but no visible scrollbar, like VSCode. */
  overflow-y: auto;
  scrollbar-width: none;
}
.commit-input-wrap textarea::-webkit-scrollbar { width: 0; height: 0; display: none; }
.gen-msg-btn {
  position: absolute;
  right: 4px;
  top: 4px;
  width: 22px;
  height: 22px;
  background: transparent;
  border: none;
  color: #c5c5c5;
  cursor: pointer;
  font-size: 13px;
  border-radius: 2px;
  display: flex;
  align-items: center;
  justify-content: center;
}
.gen-msg-btn:hover { background: rgba(255,255,255,0.12); color: #ffffff; }
/* The Commit bar is one continuous blue bar: the row owns the background, and
   both the main button and the ⌄ dropdown are transparent on top of it — so the
   right corner shares the exact same background as the rest of the bar. */
.commit-row {
  display: flex;
  background: #0e639c;
  border: 1px solid #0e639c;
  border-radius: 2px;
  overflow: hidden;
}
.commit-row:hover { background: #1177bb; border-color: #1177bb; }
/* Nothing to commit: VSCode dims the whole bar (button + chevron) to 40%. */
.commit-row.row-disabled { opacity: 0.4; pointer-events: none; }
/* Syncing: dim the bar too, but keep it hit-testable so the tooltip still shows. */
.commit-row.row-syncing { opacity: 0.4; }
.commit-row.row-disabled .commit-btn,
.commit-row.row-disabled .commit-more { cursor: default; }
.commit-btn {
  flex: 1;
  background: transparent;
  color: #ffffff;
  border: none;
  border-radius: 0;
  padding: 4px 8px;
  font-size: 13px;
  cursor: pointer;
  font-weight: 600;
}
.commit-btn.sync-btn { display: flex; align-items: center; justify-content: center; gap: 6px; }
.sync-arrow { font-weight: 700; }
/* While a sync is in flight VSCode spins the circular-arrows icon clockwise and
   keeps the bar at full opacity (only re-clicks are suppressed). */
.sync-icon { transform-origin: 50% 50%; }
.sync-icon.spinning { animation: scm-sync-spin 1s linear infinite; }
@keyframes scm-sync-spin { to { transform: rotate(360deg); } }
.commit-more {
  width: 24px;
  background: transparent;
  color: #ffffff;
  border: none;
  border-left: 1px solid rgba(255,255,255,0.25);
  border-radius: 0;
  cursor: pointer;
  font-size: 10px;
  display: flex;
  align-items: center;
  justify-content: center;
}
.commit-dropdown { position: relative; display: flex; }
.commit-menu {
  position: absolute;
  top: calc(100% + 2px);
  right: 0;
  z-index: 50;
  min-width: 170px;
  background: #252526;
  border: 1px solid #454545;
  border-radius: 4px;
  box-shadow: 0 4px 12px rgba(0,0,0,0.5);
  padding: 4px 0;
}
.commit-menu .menu-item {
  padding: 5px 14px;
  font-size: 13px;
  color: #cccccc;
  cursor: pointer;
  white-space: nowrap;
}
.commit-menu .menu-item:hover { background: #094771; color: #ffffff; }

/* groups */
.groups { flex: 1; min-height: 0; overflow-y: auto; }
.group { border-bottom: 1px solid #1e1e1e; }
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
.gt-count {
  margin-left: 4px;
  background: #4d4d4d;
  color: #cccccc;
  border-radius: 10px;
  padding: 0 6px;
  font-size: 11px;
  font-weight: 400;
  line-height: 16px;
  min-width: 16px;
  text-align: center;
  box-sizing: border-box;
  flex-shrink: 0;
}
.group-actions {
  margin-left: auto;
  display: flex;
  gap: 2px;
  opacity: 0;
  transition: opacity .12s;
}
.group-title:hover .group-actions { opacity: 1; }

/* file rows */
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
.file-item .status {
  width: 16px;
  flex-shrink: 0;
  text-align: center;
  font-weight: 700;
  font-size: 12px;
  margin-left: 4px;
}
.file-name {
  flex: 1;
  min-width: 0;
  overflow: hidden;
  text-overflow: ellipsis;
  white-space: nowrap;
}
.file-name .basename { color: #cccccc; }
.file-name .dirname { color: #858585; margin-left: 6px; font-size: 12px; }
.file-name.deleted, .file-name.deleted .basename, .file-name.deleted .dirname {
  text-decoration: line-through;
  text-decoration-color: #f48771;
}
.file-actions {
  margin-left: auto;
  display: none;
  gap: 2px;
  flex-shrink: 0;
}
.file-item:hover .file-actions { display: flex; }
.file-item.empty { color: #6e6e6e; font-style: italic; justify-content: center; padding-left: 12px; }

/* sidebar folder-tree rows (View as Tree mode) */
.tree-folder {
  display: flex;
  align-items: center;
  gap: 6px;
  height: 22px;
  padding: 0 8px;
  cursor: pointer;
  color: #cccccc;
  font-size: 13px;
  white-space: nowrap;
  overflow: hidden;
}
.tree-folder:hover { background: #2a2d2e; }
.tree-folder .caret { flex-shrink: 0; }
.folder-name {
  flex: 1;
  min-width: 0;
  overflow: hidden;
  text-overflow: ellipsis;
  color: #cccccc;
}
/* VSCode keeps the status dot at the trailing edge; the action buttons appear
   immediately to its left on hover. */
.tree-folder .folder-actions { margin-left: auto; }
.tree-folder:hover .folder-actions { display: flex; }
.tree-folder .folder-status-dot {
  flex: none;
  width: 8px;
  height: 8px;
  margin-left: 8px;
  margin-right: 4px;
  border-radius: 50%;
  background: #8c8c8c;
}
.tree-folder .folder-status-dot.modified { background: #e2c08d; }
.tree-folder .folder-status-dot.untracked { background: #73c991; }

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

/* status colors (VSCode Dark+) */
.s-M { color: #e2c08d; }   /* modified */
.s-A { color: #81b88b; }   /* added */
.s-D { color: #f48771; }   /* deleted */
.s-R { color: #73c991; }   /* renamed */
.s-C { color: #81b88b; }   /* copied */
.s-U { color: #f48771; }   /* conflict/unmerged */
.s-untracked { color: #81b88b; }
</style>
