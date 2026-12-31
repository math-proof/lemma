<template>
  <aside class="sidebar scm-sidebar" :style="{ width: sidebarWidth + 'px' }">
    <div class="scm-header">
      <div class="scm-title"><span class="scm-name">Source Control</span></div>
      <div class="scm-actions">
        <button class="icon-btn" :class="{ active: viewAsTree }" :title="viewAsTree ? 'View as List' : 'View as Tree'" @click="toggleViewAsTree"><span class="codicon" :class="viewAsTree ? 'codicon-list-flat' : 'codicon-list-tree'" aria-hidden="true"></span></button>
        <button v-if="!readOnly" class="icon-btn" title="Commit" @click="doCommit()">✓</button>
        <button class="icon-btn" title="Refresh" @click="refresh">↻</button>
        <button class="icon-btn" title="Views and More Actions...">⋯</button>
      </div>
    </div>

    <div v-if="!readOnly" class="commit-box">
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

    <div class="groups" tabindex="0" @keydown="onGroupsKeydown">
      <!-- STAGED CHANGES -->
      <div v-if="status.staged.length" class="group">
        <div class="group-title" :class="{ active: isScmFocus('group', 'staged', true) }" @click="onScmGroupClick(true)">
          <span class="caret" :class="{ collapsed: !stagedOpen }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
          <span class="gt-label">Staged Changes</span>
          <div class="group-actions" @click.stop>
            <button v-if="!readOnly" class="icon-btn" title="Unstage All Changes" @click="unstageAll()">−</button>
          </div>
          <span class="gt-count">{{ status.staged.length }}</span>
        </div>
        <div v-show="stagedOpen" class="file-list">
          <template v-if="!viewAsTree">
            <div
              v-for="f in status.staged" :key="'s:' + f.path"
              class="file-item" :class="{ active: isSelected(f.path, true) }"
              @click="onScmFileClick(f, true)"
              @contextmenu.prevent.stop="openContextMenu($event, f, false, true)"
            >
              <span class="file-name" :class="{ deleted: f.x === 'D' }">
                <span class="basename">{{ baseName(f.path) }}</span>
                <span class="dirname">{{ dirName(f.path) }}</span>
              </span>
              <div class="file-actions" @click.stop>
                <button class="icon-btn" title="Open File" @click="openFileForEdit(f)">
                  <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6.5 4.5H4.4c-.77 0-1.4.63-1.4 1.4v7.2c0 .77.63 1.4 1.4 1.4h7.2c.77 0 1.4-.63 1.4-1.4V9"/><path d="M6.6 7.1c0-2.1 1.5-3.4 3.8-3.4"/><path d="M8.7 1.9l2.4 1.8-2.4 1.8"/></svg>
                </button>
                <button v-if="!readOnly" class="icon-btn" title="Unstage Changes" @click="unstageFile(f)">−</button>
              </div>
              <span class="status" :class="'s-' + (f.x || 'M')" :title="statusTitle(f)">{{ f.x || 'M' }}</span>
            </div>
          </template>
          <template v-else>
            <template v-for="row in stagedTreeRows" :key="'st:' + (row.kind === 'folder' ? row.path : row.file.path)">
              <div v-if="row.kind === 'folder'" class="tree-folder"
                   :class="{ active: isScmFocus('folder', row.path, true) }"
                   :style="{ paddingLeft: (row.depth * 12 + 8) + 'px' }"
                   @click="onScmFolderClick(row.path, true)"
                   @contextmenu.prevent.stop="openContextMenu($event, { path: row.path, directory: true }, true, true)">
                <span class="caret" :class="{ collapsed: !row.open }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
                <span class="folder-name">{{ row.name }}</span>
              </div>
              <div v-else class="file-item" :class="{ active: isSelected(row.file.path, true) }"
                   :style="{ paddingLeft: (row.depth * 12 + 22) + 'px' }"
                   @click="onScmFileClick(row.file, true)"
                   @contextmenu.prevent.stop="openContextMenu($event, row.file, false, true)">
                <span class="file-name" :class="{ deleted: row.file.x === 'D' }">
                  <span class="basename">{{ baseName(row.file.path) }}</span>
                </span>
                <div class="file-actions" @click.stop>
                  <button class="icon-btn" title="Open File" @click="openFileForEdit(row.file)">
                    <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6.5 4.5H4.4c-.77 0-1.4.63-1.4 1.4v7.2c0 .77.63 1.4 1.4 1.4h7.2c.77 0 1.4-.63 1.4-1.4V9"/><path d="M6.6 7.1c0-2.1 1.5-3.4 3.8-3.4"/><path d="M8.7 1.9l2.4 1.8-2.4 1.8"/></svg>
                  </button>
                  <button v-if="!readOnly" class="icon-btn" title="Unstage Changes" @click="unstageFile(row.file)">−</button>
                </div>
                <span class="status" :class="'s-' + (row.file.x || 'M')" :title="statusTitle(row.file)">{{ row.file.x || 'M' }}</span>
              </div>
            </template>
          </template>
        </div>
      </div>

      <!-- CHANGES (hidden entirely when the working tree is clean) -->
      <div v-if="status.changes.length" class="group">
        <div class="group-title" :class="{ active: isScmFocus('group', 'changes', false) }" @click="onScmGroupClick(false)">
          <span class="caret" :class="{ collapsed: !changesOpen }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
          <span class="gt-label">Changes</span>
          <div class="group-actions" @click.stop>
            <button v-if="!readOnly" class="icon-btn" title="Stage All Changes" @click="stageAll()">＋</button>
            <button v-if="!readOnly" class="icon-btn" title="Discard All Changes" @click="discardAll()">↶</button>
          </div>
          <span class="gt-count">{{ status.changes.length }}</span>
        </div>
        <div v-show="changesOpen" class="file-list">
          <div v-if="!status.changes.length" class="file-item empty">no changes</div>
          <template v-else-if="!viewAsTree">
            <div
              v-for="f in status.changes" :key="'c:' + f.path"
              class="file-item change-file" :data-path="f.path" :class="{ active: isSelected(f.path, false) }"
              @click="onScmFileClick(f, false)"
              @contextmenu.prevent.stop="openContextMenu($event, f, false, false)"
            >
              <span class="file-name" :class="{ deleted: f.y === 'D' }">
                <span class="basename">{{ baseName(f.path) }}</span>
                <span class="dirname">{{ dirName(f.path) }}</span>
              </span>
              <div class="file-actions" @click.stop>
                <button class="icon-btn" title="Open File" @click="openFileForEdit(f)">
                  <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6.5 4.5H4.4c-.77 0-1.4.63-1.4 1.4v7.2c0 .77.63 1.4 1.4 1.4h7.2c.77 0 1.4-.63 1.4-1.4V9"/><path d="M6.6 7.1c0-2.1 1.5-3.4 3.8-3.4"/><path d="M8.7 1.9l2.4 1.8-2.4 1.8"/></svg>
                </button>
                <button v-if="!readOnly" class="icon-btn" title="Discard Changes" @click="discardFile(f)">↶</button>
                <button v-if="!readOnly" class="icon-btn" title="Stage Changes" @click="stageFile(f)">＋</button>
              </div>
              <span class="status" :class="statusClass(f)" :title="statusTitle(f)">{{ statusGlyph(f) }}</span>
            </div>
          </template>
          <template v-else>
            <template v-for="row in changesTreeRows" :key="'ch:' + (row.kind === 'folder' ? row.path : row.file.path)">
              <div v-if="row.kind === 'folder'" class="tree-folder"
                   :class="{ active: isScmFocus('folder', row.path, false) }"
                   :style="{ paddingLeft: (row.depth * 12 + 8) + 'px' }"
                   :title="folderTitle(row.path)"
                   @click="onScmFolderClick(row.path, false)"
                   @contextmenu.prevent.stop="openContextMenu($event, { path: row.path, directory: true }, true, false)">
                <span class="caret" :class="{ collapsed: !row.open }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
                <span class="folder-name">{{ row.name }}</span>
                <div class="file-actions folder-actions" @click.stop>
                  <button v-if="!readOnly" class="icon-btn" title="Discard Changes" @click="discardFolder(row.path)">↶</button>
                  <button v-if="!readOnly" class="icon-btn" title="Stage Changes" @click="stageFolder(row.path)">＋</button>
                </div>
                <span class="folder-status-dot" :class="folderStatusClass(row.path)"
                      :title="folderTitle(row.path)" aria-hidden="true"></span>
              </div>
              <div v-else class="file-item change-file" :data-path="row.file.path" :class="{ active: isSelected(row.file.path, false) }"
                   :style="{ paddingLeft: (row.depth * 12 + 22) + 'px' }"
                   @click="onScmFileClick(row.file, false)"
                   @contextmenu.prevent.stop="openContextMenu($event, row.file, false, false)">
                <span class="file-name" :class="{ deleted: row.file.y === 'D' }">
                  <span class="basename">{{ baseName(row.file.path) }}</span>
                </span>
                <div class="file-actions" @click.stop>
                  <button class="icon-btn" title="Open File" @click="openFileForEdit(row.file)">
                    <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6.5 4.5H4.4c-.77 0-1.4.63-1.4 1.4v7.2c0 .77.63 1.4 1.4 1.4h7.2c.77 0 1.4-.63 1.4-1.4V9"/><path d="M6.6 7.1c0-2.1 1.5-3.4 3.8-3.4"/><path d="M8.7 1.9l2.4 1.8-2.4 1.8"/></svg>
                  </button>
                  <button v-if="!readOnly" class="icon-btn" title="Discard Changes" @click="discardFile(row.file)">↶</button>
                  <button v-if="!readOnly" class="icon-btn" title="Stage Changes" @click="stageFile(row.file)">＋</button>
                </div>
                <span class="status" :class="statusClass(row.file)" :title="statusTitle(row.file)">{{ statusGlyph(row.file) }}</span>
              </div>
            </template>
          </template>
        </div>
      </div>
    </div>

    <div v-if="contextMenu" class="scm-context-menu"
         :style="{ left: contextMenu.x + 'px', top: contextMenu.y + 'px' }"
         @click.stop @contextmenu.prevent.stop>
      <template v-if="!contextMenu.directory">
        <div class="context-menu-item" @click="contextOpenChanges">Open Changes</div>
        <div class="context-menu-item" @click="contextOpenFile">Open File</div>
        <div class="context-menu-separator"></div>
      </template>
      <template v-if="!readOnly">
      <template v-if="contextMenu.staged">
        <div class="context-menu-item" @click="contextUnstage">Unstage Changes</div>
      </template>
      <template v-else>
        <div class="context-menu-item" @click="contextDiscard">Discard Changes</div>
        <div class="context-menu-item" @click="contextStage">Stage Changes</div>
      </template>
      <div class="context-menu-separator"></div>
      <div class="context-menu-item" @click="contextIgnore">Add to .gitignore</div>
      </template>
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
import axios from "axios";
import { nextChangeFile } from "../js/scmNavigation.js";

/* First change whose path sorts after `path` (status lists are path-sorted),
   wrapping to the last entry. Used when the neighbour we expected is already
   gone from the fresh status (e.g. it was staged elsewhere meanwhile): pick the
   row that now follows that position instead of jumping to the first file. */
function nextChangeByPathOrder(files, path) {
  const list = (Array.isArray(files) ? files : []).filter((f) => f && f.path);
  if (!list.length) return null;
  return list.find((f) => f.path > path) || list[list.length - 1] || null;
}

const self = new Vue({
  data() {
    return {
      // Draft commit message typed in the SCM input (or generated from a file).
      // Not persisted: like VSCode, it lives as long as the session.
      commitMessage: '',
      menuOpen: false, // commit "More Actions" dropdown
      contextMenu: null, // { x, y, target, directory, staged }
      treeOpen: {}, // folder path -> false when collapsed; folders default open
      // Git status snapshot — this component owns it (fetched + polled here).
      status: { ok: false, root: '', branch: '', upstream: '', staged: [], changes: [], untracked: [], ahead: 0, behind: 0 },
      // Flat list vs folder tree (persisted under the legacy top-level
      // `viewAsTree` settings key by vscode.vue).
      viewAsTree: false,
      // A "Sync Changes" push is in flight (button dims/spins).
      syncing: false,
      // Expand/collapse state of the Staged Changes and Changes groups.
      // Persisted under the legacy top-level `stagedOpen`/`changesOpen`
      // settings keys by vscode.vue.
      stagedOpen: true,
      changesOpen: true,
      // Row the arrow keys move. Separate from the open editor so a folder can be focused.
      scmFocus: null,
      // Where to move the editor selection once the status refresh after a
      // stage completes: { from, nextPath } | null.
      pendingStageNav: null,
      // Same idea for unstage: advance to the next remaining Staged Changes row.
      pendingUnstageNav: null,
    };
  },

  mounted() {
    // Close the commit dropdown when clicking outside it.
    this._onDocClick = (e) => {
      if (this.menuOpen && !e.target.closest('.commit-dropdown')) this.menuOpen = false;
      if (this.contextMenu && !e.target.closest('.scm-context-menu')) this.contextMenu = null;
    };
    this._onDocKeydown = (e) => {
      if (e.key === 'Escape') { this.menuOpen = false; this.contextMenu = null; }
    };
    this._closeContextOnScroll = () => { this.contextMenu = null; };
    document.addEventListener('click', this._onDocClick);
    document.addEventListener('keydown', this._onDocKeydown, true);
    window.addEventListener('resize', this._closeContextOnScroll);
    document.querySelector('.groups')?.addEventListener('scroll', this._closeContextOnScroll, true);
    // Own the status polling — this component is always mounted (v-show).
    this._poll = setInterval(() => this.loadStatus(), 5000);
  },

  unmounted() {
    document.removeEventListener('click', this._onDocClick);
    document.removeEventListener('keydown', this._onDocKeydown, true);
    window.removeEventListener('resize', this._closeContextOnScroll);
    document.querySelector('.groups')?.removeEventListener('scroll', this._closeContextOnScroll, true);
    if (this._poll) clearInterval(this._poll);
  },

  watch: {
    scmVisible(visible) {
      if (visible) {
        this.revealSelected();
        if (this.selectedStaged != null) this.focusGroups();
      }
    },
    selectedStaged() { this.revealSelected(); },
    selected: {
      deep: true,
      handler() { this.revealSelected(); },
    },
    viewAsTree() { this.revealSelected(); },
  },

  computed: {
    readOnly() { return this.$parent?.readOnly !== false; },
    /* Sidebar width is parent-owned UI state; read it directly (reactive). */
    sidebarWidth() {
      return this.$parent?.sidebarWidth ?? 260;
    },
    /* Active editor file; owned by vscode.vue and read through $parent. */
    selected() {
      return this.$parent?.selected ?? null;
    },
    scmVisible() {
      return this.$parent?.currentActivity === 'scm';
    },
    // Plain editor tabs have no diff side. Prefer working changes when both exist.
    selectedStaged() {
      const file = this.selected;
      if (!file || file.untitled) return null;
      const matches = entry => entry.path === file.path;
      if ((file.plain || !file.staged) && this.status.changes.some(matches)) return false;
      if ((file.plain || file.staged) && this.status.staged.some(matches)) return true;
      return null;
    },
    /* Total changed files (staged + working tree). Authoritative count: the
       commit-button state and the ActivityBar badge both derive from it. */
    totalChanges() {
      return this.status.staged.length + this.status.changes.length;
    },
    /* Any local changes left to commit? */
    hasChanges() {
      return this.totalChanges > 0;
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
    stagedTreeRows() {
      return this.viewAsTree ? this.flattenTree(this.compactTree(this.buildTree(this.status.staged)), 0) : [];
    },
    changesTreeRows() {
      return this.viewAsTree ? this.flattenTree(this.compactTree(this.buildTree(this.status.changes)), 0) : [];
    },
    /* Visible Staged Changes rows, then Changes rows. Same order as the list. */
    scmRows() {
      const rows = [];
      const pushGroup = (files, treeRows, staged, open) => {
        if (!files.length) return;
        rows.push({ kind: 'group', path: staged ? 'staged' : 'changes', staged });
        if (!open) return;
        if (this.viewAsTree) {
          for (const row of treeRows) {
            if (row.kind === 'folder') rows.push({ kind: 'folder', path: row.path, staged });
            else rows.push({ kind: 'file', file: row.file, path: row.file.path, staged });
          }
        } else {
          for (const file of files) rows.push({ kind: 'file', file, path: file.path, staged });
        }
      };
      pushGroup(this.status.staged, this.stagedTreeRows, true, this.stagedOpen);
      pushGroup(this.status.changes, this.changesTreeRows, false, this.changesOpen);
      return rows;
    },
  },

  methods: {
    /* ---- folder tree ---- */
    isFolderOpen(path) {
      return this.treeOpen[path] !== false;
    },
    toggleFolder(path) {
      this.treeOpen = { ...this.treeOpen, [path]: !this.isFolderOpen(path) };
    },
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
    flattenTree(nodes, depth) {
      const out = [];
      for (const n of nodes) {
        if (n.type === 'file') {
          out.push({ kind: 'file', file: n.file, depth });
        } else {
          out.push({ kind: 'folder', name: n.name, path: n.path, depth, open: this.isFolderOpen(n.path) });
          if (this.isFolderOpen(n.path)) out.push(...this.flattenTree(n.children, depth + 1));
        }
      }
      return out;
    },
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
      if (this.scmFocus) return this.isScmFocus('file', path, staged);
      return this.selected?.path === path && this.selectedStaged === staged;
    },
    revealSelected() {
      if (!this.scmVisible) return;
      this.scmFocus = null;
      if (this.selectedStaged == null) return;
      if (this.selectedStaged) this.stagedOpen = true;
      else this.changesOpen = true;
      // A newly selected file may be under folders that were collapsed earlier.
      if (this.viewAsTree) {
        const parts = String(this.selected.path).split('/');
        const next = { ...this.treeOpen };
        let path = '';
        for (let i = 0; i < parts.length - 1; i++) {
          path = path ? `${path}/${parts[i]}` : parts[i];
          next[path] = true;
        }
        this.treeOpen = next;
      }
      this.scrollScmFocus();
    },
    scrollScmFocus() {
      this.$nextTick(() => {
        const row = this.$el?.querySelector('.file-item.active, .tree-folder.active, .group-title.active');
        const scroller = this.$el?.querySelector('.groups');
        if (!row || !scroller) return;
        const rowRect = row.getBoundingClientRect();
        const scrollerRect = scroller.getBoundingClientRect();
        if (rowRect.top < scrollerRect.top || rowRect.bottom > scrollerRect.bottom) {
          row.scrollIntoView({ block: 'nearest' });
        }
      });
    },

    /* ---- row context menu ---- */
    openContextMenu(e, target, directory, staged) {
      if (!target || !target.path || (directory && this.readOnly)) return;
      const rect = this.$el.getBoundingClientRect();
      this.menuOpen = false;
      this.contextMenu = {
        x: Math.max(6, e.clientX - rect.left),
        y: Math.max(6, e.clientY - rect.top),
        target: { path: target.path, directory: !!directory },
        directory: !!directory,
        staged: !!staged,
      };
      this.$nextTick(() => {
        const menu = this.$el.querySelector('.scm-context-menu');
        if (!menu || !this.contextMenu) return;
        const w = menu.offsetWidth || 220;
        const h = menu.offsetHeight || 190;
        this.contextMenu.x = Math.max(4, Math.min(this.contextMenu.x, rect.width - w - 4));
        this.contextMenu.y = Math.max(4, Math.min(this.contextMenu.y, rect.height - h - 4));
      });
    },
    takeContext() {
      const menu = this.contextMenu;
      this.contextMenu = null;
      return menu;
    },
    contextOpenChanges() {
      const menu = this.takeContext();
      if (menu) this.selectFile(menu.target, menu.staged);
    },
    contextOpenFile() {
      const menu = this.takeContext();
      if (menu) this.openFileForEdit(menu.target);
    },
    contextStage() {
      const menu = this.takeContext();
      if (menu) this.stageFile(menu.target);
    },
    contextUnstage() {
      const menu = this.takeContext();
      if (menu) this.unstageFile(menu.target);
    },
    contextDiscard() {
      const menu = this.takeContext();
      if (menu) this.discardFile(menu.target);
    },
    async addToGitignore(target) {
      if (this.readOnly) return;
      if (!target?.path) return;
      const label = target.directory ? `folder "${target.path}"` : `"${target.path}"`;
      try {
        const { data } = await axios.post('api/git/ignore', {
          path: target.path,
          directory: !!target.directory,
        });
        if (!data?.ok) {
          this.$parent?.showNotice?.(data?.error || 'Could not update .gitignore', 'err');
          return;
        }
        this.$parent?.showNotice?.(data.changed ? `Added ${label} to .gitignore` : `${label} is already ignored`, 'ok');
        await this.afterMutation();
      } catch (e) {
        this.$parent?.showNotice?.(`Could not update .gitignore: ${String(e?.message || e)}`, 'err');
      }
    },
    contextIgnore() {
      const menu = this.takeContext();
      if (menu) this.addToGitignore(menu.target);
    },

    /* ---- user actions (delegated to the parent via events) ---- */
    toggleViewAsTree() { this.viewAsTree = !this.viewAsTree; },
    toggleStagedOpen() { this.stagedOpen = !this.stagedOpen; },
    toggleChangesOpen() { this.changesOpen = !this.changesOpen; },
    onCommitInput(e) { this.commitMessage = e.target.value; },
    focusGroups() {
      this.$nextTick(() => this.$el?.querySelector('.groups')?.focus({ preventScroll: true }));
    },
    onScmGroupClick(staged) {
      this.scmFocus = { kind: 'group', path: staged ? 'staged' : 'changes', staged: !!staged };
      if (staged) this.stagedOpen = !this.stagedOpen;
      else this.changesOpen = !this.changesOpen;
      this.focusGroups();
    },
    onScmFileClick(file, staged) {
      this.scmFocus = { kind: 'file', path: file.path, staged: !!staged };
      this.selectFile(file, staged);
      this.focusGroups();
    },
    onScmFolderClick(path, staged) {
      this.scmFocus = { kind: 'folder', path, staged: !!staged };
      this.toggleFolder(path);
      this.focusGroups();
    },
    isScmFocus(kind, path, staged) {
      const focus = this.scmFocus;
      return !!focus && focus.kind === kind && focus.path === path && focus.staged === !!staged;
    },
    scmRowIndex(rows) {
      const focus = this.scmFocus;
      if (focus) {
        const i = rows.findIndex((row) => row.kind === focus.kind && row.path === focus.path && row.staged === focus.staged);
        if (i >= 0) return i;
      }
      if (this.selected) {
        return rows.findIndex((row) => row.kind === 'file' && row.path === this.selected.path && row.staged === this.selectedStaged);
      }
      return -1;
    },
    applyScmRow(row) {
      if (!row) return;
      this.scmFocus = { kind: row.kind, path: row.path, staged: row.staged };
      this.focusGroups();
      this.scrollScmFocus();
    },
    /* Up/Down over visible rows, including from Staged Changes into Changes. */
    moveScmFocus(delta) {
      const rows = this.scmRows;
      if (!rows.length) return;
      const i = this.scmRowIndex(rows);
      const next = i < 0
        ? (delta < 0 ? rows.length - 1 : 0)
        : Math.min(rows.length - 1, Math.max(0, i + delta));
      const row = rows[next];
      if (!row) return;
      if (this.scmFocus && row.kind === this.scmFocus.kind && row.path === this.scmFocus.path && row.staged === this.scmFocus.staged) return;
      this.applyScmRow(row);
    },
    /* Right: collapsed group or folder expands; an open one selects its first child. */
    moveScmRight() {
      const rows = this.scmRows;
      const i = this.scmRowIndex(rows);
      if (i < 0) return;
      const row = rows[i];
      if (row.kind === 'group') {
        const open = row.staged ? this.stagedOpen : this.changesOpen;
        if (!open) {
          if (row.staged) this.stagedOpen = true;
          else this.changesOpen = true;
          return;
        }
        const child = rows[i + 1];
        if (child && child.staged === row.staged && child.kind !== 'group') this.applyScmRow(child);
        return;
      }
      if (row.kind !== 'folder') return;
      if (!this.isFolderOpen(row.path)) {
        this.treeOpen = { ...this.treeOpen, [row.path]: true };
        this.scrollScmFocus();
        return;
      }
      const child = rows[i + 1];
      if (!child || !child.path.startsWith(row.path + '/')) return;
      this.applyScmRow(child);
    },
    /* Left walks one level at a time, up to the Staged Changes or Changes header,
       then collapses that header. */
    moveScmLeft() {
      const rows = this.scmRows;
      const i = this.scmRowIndex(rows);
      if (i < 0) return;
      const row = rows[i];
      if (row.kind === 'group') {
        if (row.staged ? this.stagedOpen : this.changesOpen) {
          if (row.staged) this.stagedOpen = false;
          else this.changesOpen = false;
        }
        return;
      }
      if (row.kind === 'folder' && this.isFolderOpen(row.path)) {
        this.toggleFolder(row.path);
        return;
      }
      let parentPath = row.path;
      while (true) {
        const slash = parentPath.lastIndexOf('/');
        if (slash <= 0) break;
        parentPath = parentPath.slice(0, slash);
        const parent = rows.find((item) => item.kind === 'folder' && item.staged === row.staged && item.path === parentPath);
        if (parent) {
          this.applyScmRow(parent);
          return;
        }
      }
      this.applyScmRow({ kind: 'group', path: row.staged ? 'staged' : 'changes', staged: row.staged });
    },
    onGroupsKeydown(e) {
      if (e.target && e.target.matches && e.target.matches('input, textarea, [contenteditable="true"]')) return;
      if (e.key === 'Enter' && e.target === e.currentTarget) {
        const rows = this.scmRows;
        const row = rows[this.scmRowIndex(rows)];
        if (!row) return;
        e.preventDefault();
        if (row.kind === 'file') this.selectFile(row.file, row.staged);
        else if (row.kind === 'folder') this.toggleFolder(row.path);
        else this.onScmGroupClick(row.staged);
        return;
      }
      if (e.key === 'ArrowUp' || e.key === 'ArrowDown') {
        e.preventDefault();
        this.moveScmFocus(e.key === 'ArrowUp' ? -1 : 1);
        return;
      }
      if (e.key === 'ArrowRight') {
        e.preventDefault();
        this.moveScmRight();
        return;
      }
      if (e.key === 'ArrowLeft') {
        e.preventDefault();
        this.moveScmLeft();
      }
    },
    /* Open the clicked entry in the editor area. The editor state (selection,
       preview tab, loaded diff) lives in the parent, so this drives it through
       `$parent`; vscode.vue's selectFile simply delegates here. */
    selectFile(f, staged) {
      if (!f) return;
      const p = this.$parent;
      if (!p) return;
      // Untracked files have no baseline to compare against — open them as
      // a normal editable file instead of a diff.
      if (f.untracked) { p.openFileForEdit(f); return; }
      // VSCode opens a deletion in a normal editor showing the last committed
      // content — there is no diff editor for a file that no longer exists.
      if (staged ? f.x === 'D' : f.y === 'D') { p.openDeletedFile(f, staged); return; }
      if (p.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
      p.stashUntitled();
      p.restorePanelForEditor();
      p.searchEditorActiveId = null;
      p.pinnedPath = null;
      p.previewTab = { path: f.path, staged: !!staged };
      p.selected = { path: f.path, staged: !!staged };
      p.promoteActiveTab?.();
      p.trimOpenEditors();
      p.loadDiff();
    },
    openFileForEdit(f) { this.$parent?.openFileForEdit(f); },
    /* Editor-side half of staging: remember where to move selection once the
       status refresh lands. */
    noteStageNavigation(f, nextPath) {
      const sel = this.$parent?.selected;
      const advance = !f.directory && sel && !sel.staged && sel.path === f.path;
      this.pendingStageNav = advance ? { from: f.path, nextPath } : null;
    },
    /* Stage one path (`git add -- path`). The git call belongs here with the
       rest of the SCM view; editor-side navigation is handed to the parent. */
    async stageFile(f) {
      if (this.readOnly) return;
      if (!f) return;
      const rows = this.viewAsTree
        ? this.changesTreeRows.filter((row) => row.kind === 'file').map((row) => row.file)
        : this.status.changes;
      const next = nextChangeFile(rows, f.path);
      this.noteStageNavigation(f, next ? next.path : null);
      try {
        const { data } = await axios.post('api/git/stage', { path: f.path });
        if (!data.ok) { this.$parent?.showNotice?.(data.error || 'stage failed', 'err'); return; }
      } catch (e) {
        this.$parent?.showNotice?.(`stage failed: ${String(e?.message || e)}`, 'err');
        return;
      }
      await this.afterMutation();
    },
    stageFolder(path) { return this.stageFile({ path, directory: true }); },
    /* Unstage one path (index → HEAD), keeping its worktree content. */
    async unstageFile(f) {
      if (this.readOnly) return;
      if (!f) return;
      const next = f.directory
        ? null
        : nextChangeFile(
          this.viewAsTree
            ? this.stagedTreeRows.filter((row) => row.kind === 'file').map((row) => row.file)
            : this.status.staged,
          f.path,
        );
      try {
        const { data } = await axios.post('api/git/unstage', { path: f.path });
        if (!data.ok) { this.$parent?.showNotice?.(data.error || 'unstage failed', 'err'); return; }
      } catch (e) {
        this.$parent?.showNotice?.(`unstage failed: ${String(e?.message || e)}`, 'err');
        return;
      }
      this.pendingUnstageNav = f.directory
        ? null
        : { from: f.path, nextPath: next ? next.path : null };
      await this.afterMutation();
    },
    async stageAll() {
      if (this.readOnly) return;
      try {
        const { data } = await axios.post('api/git/stage', { all: true });
        if (!data.ok) { this.$parent?.showNotice?.(data.error || 'stage all failed', 'err'); return; }
      } catch (e) {
        this.$parent?.showNotice?.(`stage all failed: ${String(e?.message || e)}`, 'err');
        return;
      }
      await this.afterMutation();
    },
    async unstageAll() {
      if (this.readOnly) return;
      try {
        const { data } = await axios.post('api/git/unstage', { all: true });
        if (!data.ok) { this.$parent?.showNotice?.(data.error || 'unstage all failed', 'err'); return; }
      } catch (e) {
        this.$parent?.showNotice?.(`unstage all failed: ${String(e?.message || e)}`, 'err');
        return;
      }
      await this.afterMutation();
    },
    async discardFile(f) {
      if (this.readOnly) return;
      if (!f) return;
      const target = f.directory ? `folder "${f.path}" and all its contents` : `"${f.path}"`;
      if (!confirm(`Discard changes to ${target}? This cannot be undone.`)) return;
      try {
        const { data } = await axios.post('api/git/discard', { path: f.path });
        if (!data.ok) { this.$parent?.showNotice?.(data.error || 'discard failed', 'err'); return; }
      } catch (e) {
        this.$parent?.showNotice?.(`discard failed: ${String(e?.message || e)}`, 'err');
        return;
      }
      await this.afterMutation();
    },
    discardFolder(path) { return this.discardFile({ path, directory: true }); },
    async discardAll() {
      if (this.readOnly) return;
      if (!confirm('Discard ALL uncommitted working tree changes? This cannot be undone.')) return;
      try {
        const { data } = await axios.post('api/git/discard', { all: true });
        if (!data.ok) { this.$parent?.showNotice?.(data.error || 'discard all failed', 'err'); return; }
      } catch (e) {
        this.$parent?.showNotice?.(`discard all failed: ${String(e?.message || e)}`, 'err');
        return;
      }
      await this.afterMutation();
    },
    generateMessage() {
      const files = (this.status.staged.length ? this.status.staged : this.status.changes)
        .map((f) => this.baseName(f.path));
      const n = files.length;
      if (!n) { this.$parent?.showNotice?.('No changes to generate a message from', 'err'); return; }
      const list = files.slice(0, 3).join(', ') + (n > 3 ? ` +${n - 3}` : '');
      this.commitMessage = `Update ${list}`;
    },
    /* "Sync Changes": push outgoing commits. Owned here together with the
       in-flight flag; notices and post-mutation refresh are parent concerns. */
    async syncChanges() {
      if (this.readOnly) return;
      if (this.syncing) return; // re-entry guard
      this.syncing = true;
      try {
        const { data } = await axios.post('api/git/push', {});
        this.$parent?.showNotice?.(
          data.ok ? 'Pushed to remote' : (data.error || 'push failed'),
          data.ok ? 'ok' : 'err',
        );
      } catch (e) {
        this.$parent?.showNotice?.(`sync failed: ${String(e?.message || e)}`, 'err');
      } finally {
        this.syncing = false;
      }
      await this.afterMutation();
    },
    /* Deleted-on-disk detection for open editors (VSCode strikes their names).
       The open tabs/selection are read from vscode.vue; the result is stored
       there too, since the tab strip renders it. */
    async refreshMissingPaths() {
      const p = this.$parent;
      if (!p) return;
      const paths = Array.from(new Set(
        (p.editorTabs || []).map((t) => t.path)
          .concat(p.selected ? [p.selected.path] : [])
          .filter((x) => x && !p.isUntitledPath?.(x) && !x.startsWith('/')),
      ));
      if (!paths.length) {
        if (Object.keys(p.missingPaths || {}).length) p.missingPaths = {};
        return;
      }
      try {
        const { data } = await axios.post('api/exists.json', { paths });
        const missing = {};
        for (const x of paths) {
          if (data && data.exists && data.exists[x] === false) missing[x] = true;
        }
        p.missingPaths = missing;
      } catch { /* transient — keep the previous state */ }
    },
    /* Called after each successful fetch: keeps the open editor in sync with
       the fresh status (advance after staging, drop stale previews). The
       editor/tabs themselves are owned by vscode.vue and reached via $parent. */
    reconcileStatus(data) {
      const p = this.$parent;
      if (!p) return;
      p.statusLoaded = true;

      // After unstaging from Staged Changes, keep the review flow moving by
      // selecting the next remaining staged entry in the same diff pane.
      if (this.pendingUnstageNav) {
        const nav = this.pendingUnstageNav;
        const remainingStaged = data.staged.filter((entry) => entry.path !== nav.from);
        let nextStaged = nav.nextPath
          ? remainingStaged.find((entry) => entry.path === nav.nextPath)
          : null;
        if (!nextStaged) nextStaged = nextChangeByPathOrder(remainingStaged, nav.from);
        this.pendingUnstageNav = null;
        this.pendingStageNav = null;
        if (nextStaged) {
          this.scmFocus = { kind: 'file', path: nextStaged.path, staged: true };
          p.selectFile(nextStaged, true);
          this.refreshMissingPaths();
          return;
        }
      }

      const sel = p.selected;
      // A suggestion only applies while its source file remains active.
      if (this.pendingStageNav && (!sel || sel.path !== this.pendingStageNav.from)) {
        this.pendingStageNav = null;
      }
      const preferredPath = this.pendingStageNav && this.pendingStageNav.nextPath;
      const stillThere = sel && (
        (sel.staged && data.staged.some((f) => f.path === sel.path)) ||
        (!sel.staged && data.changes.some((f) => f.path === sel.path))
      );
      // A file picked from the breadcrumb may have no pending changes; keep it.
      // Exception: the user just staged that very file — notably a deletion,
      // which opens in a pinned plain editor — so advance to the next change.
      // On first load (no selection yet) stay on the empty welcome page —
      // don't auto-open a comparative view.
      const justStaged = !!(this.pendingStageNav && sel && this.pendingStageNav.from === sel.path);
      if (sel && !stillThere && (justStaged || sel.path !== p.pinnedPath)) {
        const preferred = preferredPath
          ? data.changes.find((f) => f.path === preferredPath)
          : null;
        // If the expected successor is no longer in the list, keep the
        // position: take the change that now sorts right after it.
        const anchor = preferredPath || sel.path;
        const nearest = preferred ? null : nextChangeByPathOrder(data.changes, anchor);
        this.pendingStageNav = null;
        // Entries in `data.changes` are the working-tree side. Their `staged`
        // flag is about the index column (an `MD` file has staged=true), so it
        // must NOT be forwarded — selecting the change view has to stay
        // unstaged, otherwise a worktree deletion opens as a staged diff.
        const nextChange = preferred || nearest;
        if (nextChange) p.selectFile(nextChange, false);
        else if (data.staged[0]) p.selectFile(data.staged[0], true);
        else {
          // The diff preview no longer exists. Drop that stale preview
          // and fall back to the first pinned file/search tab, if any.
          if (!sel.plain && p.previewTab && p.previewTab.path === sel.path)
            p.previewTab = null;
          p.selected = null;
          p.diff = null;
          p.activateFirstOpenEditor?.();
        }
      }
      this.refreshMissingPaths();
    },
    /* Refresh the status snapshot, then let the open diff follow the new rows.
       Called after every git mutation here; Search.vue reaches it through
       $parent.SourceControl for its replace-all flow. */
    async afterMutation() {
      await this.loadStatus();
      const p = this.$parent;
      if (p?.selected) p.loadDiff?.();
      else if (p) p.diff = null;
    },
    /* Fetch the git status snapshot and reconcile the open editor after it.
       Called on mount, every 5s, and after mutations. */
    async loadStatus() {
      try {
        const { data } = await axios.get('api/git/status.json');
        if (data && data.ok) {
          this.status = data;
          this.reconcileStatus(data);
        }
      } catch (e) { /* keep previous status; transient */ }
    },
    refresh() { return this.loadStatus(); },
    /* Commit from the SCM input. An empty message opens the temporary
       COMMIT_EDITMSG editor (like `git commit`); otherwise stage all if
       needed, commit, clear the input, and optionally push. */
    async doCommit(mode = 'commit') {
      if (this.readOnly) return;
      this.menuOpen = false;
      const msg = String(this.commitMessage || '').trim();
      if (!msg) {
        try {
          const { data } = await axios.get('api/git/commit-msg.json');
          if (data && data.ok) {
            this.$parent?.openFileForEdit?.({ path: data.path });
            return;
          }
        } catch { /* fall through for commit-message failures */ }
        this.$parent?.showNotice?.('Please enter a commit message', 'err');
        return;
      }
      try {
        if (mode !== 'amend' && !this.status.staged.length) {
          const { data: s } = await axios.post('api/git/stage', { all: true });
          if (!s.ok) { this.$parent?.showNotice?.(s.error || 'stage failed', 'err'); return; }
        }
        const { data } = await axios.post('api/git/commit', { message: msg, amend: mode === 'amend' });
        if (!data.ok) {
          this.$parent?.showNotice?.(data.error || 'commit failed', 'err');
          await this.afterMutation();
          return;
        }
        this.commitMessage = '';
        // Reset the temporary message file so the next commit starts fresh.
        axios.post('api/git/write', { path: '.git/COMMIT_EDITMSG', content: '' }).catch(() => {});
        this.$parent?.showNotice?.(`Committed ${data.commit ? data.commit.slice(0, 8) : ''}`.trim(), 'ok');
        if (mode === 'push' || mode === 'sync') {
          const { data: p } = await axios.post('api/git/push', {});
          this.$parent?.showNotice?.(p.ok ? 'Pushed to remote' : (p.error || 'push failed'), p.ok ? 'ok' : 'err');
        }
      } catch (e) {
        this.$parent?.showNotice?.(`commit failed: ${String(e?.message || e)}`, 'err');
      }
      await this.afterMutation();
    },
  },
});

const {
  readOnly,
  status, syncing, sidebarWidth, viewAsTree, stagedOpen, changesOpen, menuOpen, contextMenu, treeOpen, commitMessage, totalChanges, hasChanges, commitPlaceholder, commitTooltip, syncTooltip,
  stagedTreeRows, changesTreeRows,
  statusGlyph, statusClass, statusTitle, absolutePath, folderStatusClass, folderTitle,
  baseName, dirName, isSelected,
  isFolderOpen, toggleFolder, buildTree, flattenTree, compactTree,
  openContextMenu, contextOpenChanges, contextOpenFile, contextStage, contextUnstage,
  contextDiscard, contextIgnore,
  toggleViewAsTree, toggleStagedOpen, toggleChangesOpen,
  onCommitInput, selectFile, onScmGroupClick, onScmFileClick, onScmFolderClick, isScmFocus, onGroupsKeydown,
  openFileForEdit, stageFile, stageFolder, unstageFile,
  stageAll, unstageAll, discardFile, discardFolder, discardAll, generateMessage,
  syncChanges, refresh, doCommit,
} = self.globals;
</script>

<style scoped>
.scm-sidebar { position: relative; }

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

/* SCM row context menu (VSCode-style native popup). Coordinates are relative
   to the sidebar so the menu stays clipped inside it. */
.scm-context-menu {
  position: absolute;
  z-index: 120;
  min-width: 218px;
  max-width: calc(100% - 8px);
  padding: 4px 0;
  box-sizing: border-box;
  background: #252526;
  border: 1px solid #454545;
  border-radius: 4px;
  box-shadow: 0 4px 14px rgba(0, 0, 0, 0.55);
  color: #cccccc;
  font: 13px/1.4 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
  user-select: none;
}
.context-menu-item {
  padding: 6px 18px;
  white-space: nowrap;
  cursor: pointer;
}
.context-menu-item:hover,
.context-menu-item:focus {
  background: #094771;
  color: #ffffff;
  outline: none;
}
.context-menu-separator {
  height: 1px;
  margin: 4px 0;
  background: #3c3c3c;
}

/* groups */
.groups { flex: 1; min-height: 0; overflow-y: auto; outline: none; }
.tree-folder.active { background: var(--selected); }
.group-title.active { background: var(--selected); }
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
.group-title:hover:not(.active) { background: #2a2d2e; }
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
.tree-folder:hover:not(.active) { background: #2a2d2e; }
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
