<template>
  <div class="git-app">
    <div class="git-body">
      <!-- VSCode activity bar -->
      <div class="activity-bar">
        <div class="ab-icon" title="Explorer (Ctrl+Shift+E)">
          <svg viewBox="0 0 16 16" width="24" height="24" fill="currentColor" aria-hidden="true">
            <path d="M9.5 1H3.5C2.67 1 2 1.67 2 2.5v10C2 13.33 2.67 14 3.5 14h6c.83 0 1.5-.67 1.5-1.5V5.67L10.33 3 9.5 1z" opacity=".4"/>
            <path d="M12.5 3H7.5C6.67 3 6 3.67 6 4.5v8c0 .83.67 1.5 1.5 1.5h5c.83 0 1.5-.67 1.5-1.5v-8C14 3.67 13.33 3 12.5 3z"/>
          </svg>
        </div>
        <div class="ab-icon" title="Search (Ctrl+Shift+F)">
          <svg viewBox="0 0 16 16" width="24" height="24" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
            <circle cx="7" cy="7" r="4.2"/>
            <line x1="10.2" y1="10.2" x2="14" y2="14"/>
          </svg>
        </div>
        <div class="ab-icon active" title="Source Control (Ctrl+Shift+G)">
          <svg viewBox="0 0 16 16" width="24" height="24" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
            <circle cx="4" cy="3.2" r="1.5"/>
            <circle cx="4" cy="12.8" r="1.5"/>
            <circle cx="12.5" cy="8" r="1.5"/>
            <path d="M4 4.7v6.6M5.3 4c2 .5 3.2 1.9 3.2 4s-1.2 3.5-3.2 4"/>
          </svg>
          <span v-if="totalChanges" class="ab-badge">{{ totalChanges }}</span>
        </div>
      </div>

      <!-- Source Control sidebar -->
      <aside class="sidebar">
        <div class="scm-header">
          <div class="scm-title"><span class="scm-name">SOURCE CONTROL</span></div>
          <div class="scm-actions">
            <button class="icon-btn" :class="{ active: viewAsTree }" :title="viewAsTree ? 'List View' : 'View as Tree'" @click="toggleViewAsTree">≡</button>
            <button class="icon-btn" title="Commit" @click="doCommit()">✓</button>
            <button class="icon-btn" title="Refresh" @click="loadStatus">↻</button>
            <button class="icon-btn" title="Views and More Actions...">⋯</button>
          </div>
        </div>

        <div class="commit-box">
          <div class="commit-input-wrap">
            <textarea
              v-model="commitMessage" rows="2"
              :placeholder="commitPlaceholder"
              @keydown.ctrl.enter.prevent="doCommit()"
              @keydown.meta.enter.prevent="doCommit()"
            ></textarea>
            <button class="gen-msg-btn" title="Generate Commit Message" @click="generateMessage">✦</button>
          </div>
          <div class="commit-row">
            <button class="commit-btn" @click="doCommit()">✓ Commit</button>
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
          <transition name="fade">
            <div v-if="notice" class="notice" :class="notice.type">{{ notice.text }}</div>
          </transition>
        </div>

        <div class="groups">
          <!-- STAGED CHANGES -->
          <div v-if="status.staged.length" class="group">
            <div class="group-title" @click="stagedOpen = !stagedOpen">
              <span class="caret">{{ stagedOpen ? '⌄' : '›' }}</span>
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
                  <span class="status" :class="'s-' + (f.x || 'M')">{{ f.x || 'M' }}</span>
                  <span class="file-name" :class="{ deleted: f.x === 'D' }">
                    <span class="basename">{{ baseName(f.path) }}</span>
                    <span class="dirname">{{ dirName(f.path) }}</span>
                  </span>
                  <div class="file-actions" @click.stop>
                    <button class="icon-btn" title="Open File" @click="selectFile(f, true)">↗</button>
                    <button class="icon-btn" title="Unstage Changes" @click="unstageFile(f)">−</button>
                  </div>
                </div>
              </template>
              <template v-else>
                <template v-for="row in stagedTreeRows" :key="'st:' + (row.kind === 'folder' ? row.path : row.file.path)">
                  <div v-if="row.kind === 'folder'" class="tree-folder"
                       :style="{ paddingLeft: (row.depth * 12 + 8) + 'px' }"
                       @click="toggleFolder(row.path)">
                    <span class="caret">{{ isFolderOpen(row.path) ? '⌄' : '›' }}</span>
                    <span class="folder-name">{{ row.name }}</span>
                  </div>
                  <div v-else class="file-item" :class="{ active: isSelected(row.file.path, true) }"
                       :style="{ paddingLeft: (row.depth * 12 + 22) + 'px' }"
                       @click="selectFile(row.file, true)">
                    <span class="status" :class="'s-' + (row.file.x || 'M')">{{ row.file.x || 'M' }}</span>
                    <span class="file-name" :class="{ deleted: row.file.x === 'D' }">
                      <span class="basename">{{ baseName(row.file.path) }}</span>
                    </span>
                    <div class="file-actions" @click.stop>
                      <button class="icon-btn" title="Open File" @click="selectFile(row.file, true)">↗</button>
                      <button class="icon-btn" title="Unstage Changes" @click="unstageFile(row.file)">−</button>
                    </div>
                  </div>
                </template>
              </template>
            </div>
          </div>

          <!-- CHANGES -->
          <div class="group">
            <div class="group-title" @click="changesOpen = !changesOpen">
              <span class="caret">{{ changesOpen ? '⌄' : '›' }}</span>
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
                  <span class="status" :class="statusClass(f)">{{ statusGlyph(f) }}</span>
                  <span class="file-name" :class="{ deleted: f.y === 'D' }">
                    <span class="basename">{{ baseName(f.path) }}</span>
                    <span class="dirname">{{ dirName(f.path) }}</span>
                  </span>
                  <div class="file-actions" @click.stop>
                    <button class="icon-btn" title="Stage Changes" @click="stageFile(f)">＋</button>
                    <button class="icon-btn" title="Open File" @click="selectFile(f, false)">↗</button>
                    <button class="icon-btn" title="Discard Changes" @click="discardFile(f)">↶</button>
                  </div>
                </div>
              </template>
              <template v-else>
                <template v-for="row in changesTreeRows" :key="'ch:' + (row.kind === 'folder' ? row.path : row.file.path)">
                  <div v-if="row.kind === 'folder'" class="tree-folder"
                       :style="{ paddingLeft: (row.depth * 12 + 8) + 'px' }"
                       @click="toggleFolder(row.path)">
                    <span class="caret">{{ isFolderOpen(row.path) ? '⌄' : '›' }}</span>
                    <span class="folder-name">{{ row.name }}</span>
                  </div>
                  <div v-else class="file-item" :class="{ active: isSelected(row.file.path, false) }"
                       :style="{ paddingLeft: (row.depth * 12 + 22) + 'px' }"
                       @click="selectFile(row.file, false)">
                    <span class="status" :class="statusClass(row.file)">{{ statusGlyph(row.file) }}</span>
                    <span class="file-name" :class="{ deleted: row.file.y === 'D' }">
                      <span class="basename">{{ baseName(row.file.path) }}</span>
                    </span>
                    <div class="file-actions" @click.stop>
                      <button class="icon-btn" title="Stage Changes" @click="stageFile(row.file)">＋</button>
                      <button class="icon-btn" title="Open File" @click="selectFile(row.file, false)">↗</button>
                      <button class="icon-btn" title="Discard Changes" @click="discardFile(row.file)">↶</button>
                    </div>
                  </div>
                </template>
              </template>
            </div>
          </div>
        </div>
      </aside>

      <!-- editor / diff area -->
      <main class="main">
        <div v-if="!selected" class="empty">
          <div class="empty-big">⎇</div>
          Select a file from the Source Control view to open its changes.
        </div>
        <template v-else>
          <div class="diff-tabs">
            <div class="tab-side">
              <span class="tab-name" :class="{ deleted: selectedDeleted }">{{ baseName(selected.path) }}</span>
              <span class="tab-side-label">{{ selected.staged ? '(HEAD)' : '' }}</span>
            </div>
            <div class="tab-divider"></div>
            <div class="tab-side">
              <span class="tab-name" :class="{ deleted: selectedDeleted, dirty: isDirty }">{{ baseName(selected.path) }}</span>
              <span v-if="isDirty" class="dirty-dot" title="Unsaved changes — Ctrl+S to save"></span>
              <span v-if="selectedDeleted" class="tab-deleted">(Deleted)</span>
              <span class="tab-side-label">{{ selected.staged ? '(Index)' : '(Working Tree)' }}</span>
            </div>
            <div class="diff-toggle">
              <button :class="{ active: !selected.staged }" @click="setView(false)">Working Tree</button>
              <button :class="{ active: selected.staged }" @click="setView(true)">Index</button>
            </div>
          </div>
          <div class="diff-pathbar">{{ selected.path }}<span v-if="selectedDeleted" class="pathbar-deleted"> (Deleted)</span><span v-if="isDirty" class="dirty-dot" title="Unsaved changes — Ctrl+S to save"></span></div>

          <div v-if="diffLoading" class="empty">loading…</div>
          <div v-else-if="diff && diff.binary" class="empty">Binary file — diff not shown.</div>
          <div v-else-if="!diff || !diff.rows || !diff.rows.length" class="empty">
            No {{ selected.staged ? 'staged' : 'working tree' }} changes in this file.
          </div>
          <div v-else class="d2h-wrap">
            <table class="d2h" cellspacing="0" cellpadding="0">
            <colgroup>
              <col class="col-old-ln"><col class="col-old"><col class="col-new-ln"><col class="col-new">
            </colgroup>
            <tbody>
              <template v-for="(item, i) in viewRows">
                <tr v-if="item.type === 'row'" :key="'r' + i" :class="'row-' + item.row.kind">
                  <td class="ln old" :class="{ empty: !item.row.left }">{{ item.row.left ? item.row.left.no : '' }}</td>
                  <td class="code old" :class="[item.row.kind, { empty: !item.row.left }]">{{ item.row.left ? item.row.left.text : '' }}</td>
                  <td class="ln new" :class="{ empty: !item.row.right }">{{ item.row.right ? item.row.right.no : '' }}</td>
                  <td class="code new" :class="[item.row.kind, { empty: !item.row.right }]"
                      :contenteditable="canEditRight && !!item.row.right"
                      :data-row-idx="item.gIdx"
                      spellcheck="false"
                      @input="onRightInput(item, $event)">{{ item.row.right ? item.row.right.text : '' }}</td>
                </tr>
                <tr v-else :key="'f' + i" class="row-fold"
                    :title="item.expanded ? 'Double click to collapse' : 'Double click to unfold'"
                    @dblclick="toggleFold(item.key)">
                  <td colspan="4" class="fold-cell">
                    <button class="fold-snowflake"
                            :title="item.expanded ? 'Hide Unchanged Region' : 'Show Unchanged Region'"
                            @click.stop="toggleFold(item.key)">❄</button>
                    <span class="fold-label">{{ item.expanded ? (item.count + ' lines') : (item.count + ' hidden lines') }}</span>
                  </td>
                </tr>
              </template>
            </tbody>
            </table>
          </div>
        </template>
      </main>
    </div>

    <!-- VSCode status bar -->
    <div class="status-bar">
      <div class="sb-left">
        <span class="sb-item sb-branch" title="Checkout branch">⎇ {{ status.branch || '(no branch)' }}</span>
        <span v-if="status.ahead" class="sb-item" title="ahead">↑{{ status.ahead }}</span>
        <span v-if="status.behind" class="sb-item" title="behind">↓{{ status.behind }}</span>
        <span class="sb-item" title="SCM">⟳</span>
      </div>
      <div class="sb-right">
        <span class="sb-item">{{ status.branch || 'main' }}</span>
      </div>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";

console.log('import vscode.vue');

const self = new Vue({
	data() {
		return {
			status: { branch: '', upstream: '', staged: [], changes: [], untracked: [], ahead: 0, behind: 0 },
			selected: null,     // { path, staged }
			diff: null,
			diffLoading: false,
			stagedOpen: true,
			changesOpen: true,
			commitMessage: '',
			notice: null,       // { text, type: 'ok'|'err' }
			menuOpen: false,    // commit "More Actions" dropdown
			expandedFolds: {},  // fold-key -> true for unfolded unchanged regions
			edits: {},          // diff.rows index -> edited text (right pane, unsaved)
			saving: false,
			viewAsTree: false,  // sidebar file list: flat list (false) vs folder tree (true)
			treeOpen: {},       // folder path -> false when collapsed (folders default open)
		};
	},

	computed: {
		totalChanges() {
			return this.status.staged.length + this.status.changes.length;
		},
		commitPlaceholder() {
			return `Message (Ctrl+Enter to commit on "${this.status.branch || 'branch'}")`;
		},
		/* Collapse long runs of unchanged (context) lines into "N hidden lines"
		   folds, keeping `pad` context lines visible on each side of a fold. */
		viewRows() {
			const rows = (this.diff && this.diff.rows) || [];
			const out = [];
			const pad = 3; // context lines kept visible on each side of a fold
			// gIdx = the row's index in diff.rows; stable across fold toggles, so
			// edits keyed by gIdx survive a collapse/expand re-render.
			const row = (r, gIdx) => ({ type: 'row', row: r, gIdx });
			let i = 0;
			while (i < rows.length) {
				if (rows[i].kind !== 'context') {
					out.push(row(rows[i], i));
					i++;
					continue;
				}
				let j = i;
				while (j < rows.length && rows[j].kind === 'context') j++;
				const run = rows.slice(i, j);
				const L = run.length;
				if (L <= pad * 2) {
					for (let k = 0; k < L; k++) out.push(row(run[k], i + k));
				} else {
					const key = 'fold-' + i;
					const expanded = !!this.expandedFolds[key];
					const hidden = run.slice(pad, L - pad);
					for (let k = 0; k < pad; k++) out.push(row(run[k], i + k));
					out.push({ type: 'fold', key, count: hidden.length, expanded, hiddenRows: hidden });
					if (expanded) for (let k = 0; k < hidden.length; k++) out.push(row(hidden[k], i + pad + k));
					for (let k = L - pad; k < L; k++) out.push(row(run[k], i + k));
				}
				i = j;
			}
			return out;
		},
		/* Status entry for the selected file in its current view, and whether that
		   view represents a deletion (D) — used to render the red "(Deleted)" label. */
		selectedEntry() {
			if (!this.selected) return null;
			const list = this.selected.staged ? this.status.staged : this.status.changes;
			return list.find((f) => f.path === this.selected.path) || null;
		},
		selectedDeleted() {
			const e = this.selectedEntry;
			if (!e || e.untracked) return false;
			return this.selected.staged ? e.x === 'D' : e.y === 'D';
		},
		/* The right pane is the editable worktree file — editable only in the
		   Working Tree view (Index/HEAD are read-only) and only when the file
		   still exists on disk (not a deletion). */
		canEditRight() {
			return !!this.selected && !this.selected.staged && !this.selectedDeleted;
		},
		/* True when any right-pane cell has been edited since the last load/save,
		   i.e. an entry in `edits` differs from the row's original right text. */
		isDirty() {
			const rows = (this.diff && this.diff.rows) || [];
			for (const k in this.edits) {
				const r = rows[k];
				if (!r || !r.right) continue;
				if (this.edits[k] !== r.right.text) return true;
			}
			return false;
		},
		/* Flattened folder-tree rows for the sidebar file list (only non-empty
		   when viewAsTree is on). Empty array keeps the flat list rendered. */
		stagedTreeRows() {
			return this.viewAsTree ? this.flattenTree(this.buildTree(this.status.staged), 0) : [];
		},
		changesTreeRows() {
			return this.viewAsTree ? this.flattenTree(this.buildTree(this.status.changes), 0) : [];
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

		/* ---- sidebar tree view (View as Tree) ---- */
		toggleViewAsTree() {
			this.viewAsTree = !this.viewAsTree;
		},
		isFolderOpen(path) {
			return this.treeOpen[path] !== false;
		},
		toggleFolder(path) {
			this.treeOpen = { ...this.treeOpen, [path]: !this.isFolderOpen(path) };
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
		/* Flatten the tree into renderable rows, skipping collapsed folders. */
		flattenTree(nodes, depth) {
			const out = [];
			for (const n of nodes) {
				if (n.type === 'file') {
					out.push({ kind: 'file', file: n.file, depth });
				} else {
					out.push({ kind: 'folder', name: n.name, path: n.path, depth });
					if (this.isFolderOpen(n.path)) out.push(...this.flattenTree(n.children, depth + 1));
				}
			}
			return out;
		},

		showNotice(text, type = 'ok') {
			this.notice = { text, type };
			if (this.noticeTimer) clearTimeout(this.noticeTimer);
			this.noticeTimer = setTimeout(() => { this.notice = null; }, 4000);
		},

		/* ---- data loading ---- */
		async loadStatus() {
			try {
				const { data } = await axios.get('api/git/status.json');
				if (data && data.ok) {
					this.status = data;
					const sel = this.selected;
					const stillThere = sel && (
						(sel.staged && data.staged.some((f) => f.path === sel.path)) ||
						(!sel.staged && data.changes.some((f) => f.path === sel.path))
					);
					if (!stillThere) {
						const first = data.changes[0] || data.staged[0];
						if (first) { this.selected = { path: first.path, staged: !!first.staged }; this.loadDiff(); }
						else { this.selected = null; this.diff = null; }
					}
				}
			} catch (e) { /* keep previous status; transient */ }
		},

		async loadDiff() {
			if (!this.selected) { this.diff = null; this.edits = {}; return; }
			this.diffLoading = true;
			this.expandedFolds = {};
			this.edits = {}; // discard unsaved in-DOM edits; fresh diff from disk
			try {
				const { data } = await axios.get('api/git/diff.json', {
					params: { path: this.selected.path, staged: this.selected.staged ? 1 : 0 },
				});
				this.diff = data;
			} catch (e) {
				this.diff = { ok: false, error: String(e?.message || e) };
			} finally {
				this.diffLoading = false;
			}
		},

		async afterMutation() {
			await this.loadStatus();
			if (this.selected) this.loadDiff(); else this.diff = null;
		},

		selectFile(f, staged) {
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.selected = { path: f.path, staged: !!staged };
			this.loadDiff();
		},
		setView(staged) {
			if (!this.selected) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch view?')) return;
			this.selected = { ...this.selected, staged };
			this.loadDiff();
		},

		/* ---- actions (POST to api/git/*) ---- */
		async post(endpoint, body = {}) {
			const { data } = await axios.post('api/git/' + endpoint, body);
			return data;
		},
		async runAction(promise, label) {
			try {
				const data = await promise;
				if (!data.ok) { this.showNotice(data.error || `${label} failed`, 'err'); return; }
			} catch (e) {
				this.showNotice(`${label} failed: ${String(e?.message || e)}`, 'err');
				return;
			}
			await this.afterMutation();
		},

		stageFile(f) { this.runAction(this.post('stage', { path: f.path }), 'stage'); },
		unstageFile(f) { this.runAction(this.post('unstage', { path: f.path }), 'unstage'); },
		stageAll() { this.runAction(this.post('stage', { all: true }), 'stage all'); },
		unstageAll() { this.runAction(this.post('unstage', { all: true }), 'unstage all'); },

		discardFile(f) {
			if (!confirm(`Discard changes to "${f.path}"? This cannot be undone.`)) return;
			this.runAction(this.post('discard', { path: f.path }), 'discard');
		},
		discardAll() {
			if (!confirm('Discard ALL uncommitted working tree changes? This cannot be undone.')) return;
			this.runAction(this.post('discard', { all: true }), 'discard all');
		},

		generateMessage() {
			const files = (this.status.staged.length ? this.status.staged : this.status.changes)
				.map((f) => this.baseName(f.path));
			const n = files.length;
			if (!n) { this.showNotice('No changes to generate a message from', 'err'); return; }
			const list = files.slice(0, 3).join(', ') + (n > 3 ? ` +${n - 3}` : '');
			this.commitMessage = `Update ${list}`;
		},

		async doCommit(mode = 'commit') {
			this.menuOpen = false;
			const msg = this.commitMessage.trim();
			if (!msg) { this.showNotice('Please enter a commit message', 'err'); return; }
			try {
				if (mode !== 'amend' && !this.status.staged.length) {
					const s = await this.post('stage', { all: true });
					if (!s.ok) { this.showNotice(s.error || 'stage failed', 'err'); return; }
				}
				const data = await this.post('commit', { message: msg, amend: mode === 'amend' });
				if (!data.ok) { this.showNotice(data.error || 'commit failed', 'err'); await this.afterMutation(); return; }
				this.commitMessage = '';
				this.showNotice(`Committed ${data.commit ? data.commit.slice(0, 8) : ''}`.trim(), 'ok');
				if (mode === 'push' || mode === 'sync') {
					const p = await this.post('push');
					this.showNotice(p.ok ? 'Pushed to remote' : (p.error || 'push failed'), p.ok ? 'ok' : 'err');
				}
			} catch (e) {
				this.showNotice(`commit failed: ${String(e?.message || e)}`, 'err');
			}
			await this.afterMutation();
		},

		onDocClick(e) {
			if (this.menuOpen && !e.target.closest('.commit-dropdown')) this.menuOpen = false;
		},
		toggleFold(key) {
			this.expandedFolds = { ...this.expandedFolds, [key]: !this.expandedFolds[key] };
			this.reapplyEdits();
		},

		/* ---- editable right pane (VSCode-style) ----
		   The right-side cells are contenteditable. Cell text is driven by the
		   row's original text in the template (so typing never re-renders and the
		   cursor never jumps); edits are tracked in `edits[gIdx]` purely for dirty
		   detection, save reconstruction, and restoring after a fold re-render. */
		onRightInput(item, e) {
			this.edits[item.gIdx] = e.target.innerText;
		},
		/* After a fold toggle re-renders the table, re-paint saved edits into the
		   DOM cells. The focused cell is skipped so the caret doesn't jump. */
		reapplyEdits() {
			this.$nextTick(() => {
				const root = this.$el || document;
				const cells = root.querySelectorAll('td.code.new[contenteditable="true"]');
				const active = document.activeElement;
				cells.forEach((td) => {
					if (td === active) return;
					const idx = Number(td.dataset.rowIdx);
					if (Object.prototype.hasOwnProperty.call(this.edits, idx)) {
						td.innerText = this.edits[idx];
					}
				});
			});
		},
		async saveFile() {
			if (!this.isDirty || this.saving) return;
			this.saving = true;
			try {
				const rows = (this.diff && this.diff.rows) || [];
				const lines = [];
				rows.forEach((r, gIdx) => {
					if (r.right) {
						lines.push(Object.prototype.hasOwnProperty.call(this.edits, gIdx)
							? this.edits[gIdx]
							: r.right.text);
					}
				});
				const data = await this.post('write', { path: this.selected.path, content: lines.join('\n') });
				if (!data.ok) { this.showNotice(data.error || 'save failed', 'err'); return; }
				this.edits = {};
				this.showNotice(`Saved ${this.baseName(this.selected.path)}`, 'ok');
				await this.afterMutation();
			} catch (e) {
				this.showNotice(`save failed: ${String(e?.message || e)}`, 'err');
			} finally {
				this.saving = false;
			}
		},
		onKeydown(e) {
			if ((e.ctrlKey || e.metaKey) && (e.key === 's' || e.key === 'S')) {
				e.preventDefault();
				this.saveFile();
				return;
			}
			// ArrowUp/ArrowDown inside an editable diff cell: each cell is a
			// single-line contenteditable, so the browser can't move the caret to
			// the row above/below. Move focus to the adjacent editable cell and
			// keep the caret at the same column (VSCode-style vertical movement).
			const el = document.activeElement;
			if (el && el.matches && el.matches('td.code.new[contenteditable="true"]')) {
				if (e.key === 'ArrowUp') { e.preventDefault(); this.moveRowFocus(el, -1); }
				else if (e.key === 'ArrowDown') { e.preventDefault(); this.moveRowFocus(el, 1); }
			}
		},
		moveRowFocus(currentEl, dir) {
			const cells = Array.from(document.querySelectorAll('td.code.new[contenteditable="true"]'));
			const idx = cells.indexOf(currentEl);
			if (idx < 0) return;
			const target = cells[idx + dir];
			if (!target) return;
			const col = this.getCaretOffset(currentEl);
			target.focus();
			// Defer until after focus settles: focus() can reset the selection,
			// so placing the caret on the next frame preserves the intended column.
			requestAnimationFrame(() => this.setCaretOffset(target, col));
		},
		getCaretOffset(el) {
			const sel = window.getSelection();
			if (!sel || !sel.rangeCount) return 0;
			const range = sel.getRangeAt(0);
			const pre = range.cloneRange();
			pre.selectNodeContents(el);
			pre.setEnd(range.endContainer, range.endOffset);
			return pre.toString().length;
		},
		setCaretOffset(el, offset) {
			const range = document.createRange();
			const sel = window.getSelection();
			const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
			let remaining = offset, placed = false, textNode;
			while ((textNode = walker.nextNode())) {
				const len = textNode.textContent.length;
				if (remaining <= len) {
					range.setStart(textNode, Math.max(0, Math.min(remaining, len)));
					range.collapse(true);
					placed = true;
					break;
				}
				remaining -= len;
			}
			if (!placed) { range.selectNodeContents(el); range.collapse(false); }
			sel.removeAllRanges();
			sel.addRange(range);
		},
	},

	mounted() {
		this.loadStatus();
		this.pollTimer = setInterval(() => this.loadStatus(), 5000);
		document.addEventListener('mousedown', this.onDocClick);
		window.addEventListener('keydown', this.onKeydown);
	},

	unmounted() {
		if (this.pollTimer) clearInterval(this.pollTimer);
		if (this.noticeTimer) clearTimeout(this.noticeTimer);
		document.removeEventListener('mousedown', this.onDocClick);
		window.removeEventListener('keydown', this.onKeydown);
	},
});

const {
	status, selected, diff, diffLoading, stagedOpen, changesOpen,
	commitMessage, notice, menuOpen, expandedFolds, edits, saving,
	viewAsTree, treeOpen,
	totalChanges, commitPlaceholder, viewRows, selectedEntry, selectedDeleted,
	canEditRight, isDirty, stagedTreeRows, changesTreeRows,
	statusGlyph, statusClass, baseName, dirName, isSelected,
	loadStatus, selectFile, setView,
	stageFile, unstageFile, stageAll, unstageAll, discardFile, discardAll,
	generateMessage, doCommit, toggleFold,
	onRightInput, saveFile, reapplyEdits, onKeydown,
	toggleViewAsTree, isFolderOpen, toggleFolder,
} = self.globals;
</script>

<style scoped>
.git-app {
  display: flex;
  flex-direction: column;
  height: 100vh;
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", system-ui, sans-serif;
  font-size: 13px;
  color: #cccccc;
  background: #1e1e1e;
  --bg-sidebar: #252526;
  --bg-activity: #333333;
  --bg-main: #1e1e1e;
  --bg-statusbar: #007acc;
  --text: #cccccc;
  --text-dim: #858585;
  --hover: #2a2d2e;
  --selected: #094771;
  --border: #1e1e1e;
}
.git-body { display: flex; flex: 1; min-height: 0; }

/* ---------- activity bar ---------- */
.activity-bar {
  width: 48px;
  flex-shrink: 0;
  background: var(--bg-activity);
  display: flex;
  flex-direction: column;
  align-items: center;
  padding-top: 8px;
}
.ab-icon {
  width: 48px;
  height: 48px;
  display: flex;
  align-items: center;
  justify-content: center;
  font-size: 22px;
  color: #858585;
  cursor: pointer;
  position: relative;
}
.ab-icon:hover { color: #ffffff; }
.ab-icon.active { color: #ffffff; }
.ab-icon.active::before {
  content: '';
  position: absolute;
  left: 0; top: 0; bottom: 0;
  width: 2px;
  background: #ffffff;
}
.ab-icon .ab-badge {
  position: absolute;
  right: 6px;
  bottom: 6px;
  min-width: 16px;
  height: 16px;
  padding: 0 3px;
  box-sizing: border-box;
  background: #007acc;
  color: #ffffff;
  border-radius: 8px;
  font-size: 10px;
  font-weight: 700;
  line-height: 16px;
  text-align: center;
  pointer-events: none;
}

/* ---------- sidebar ---------- */
.sidebar {
  width: 320px;
  min-width: 300px;
  max-width: 420px;
  flex-shrink: 0;
  background: var(--bg-sidebar);
  display: flex;
  flex-direction: column;
  border-right: 1px solid #1e1e1e;
  overflow: hidden;
}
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
  resize: vertical;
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
.commit-input-wrap textarea { padding-right: 30px; }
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
.commit-dropdown { position: relative; }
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
.notice { font-size: 12px; padding: 3px 6px; border-radius: 2px; }
.notice.ok { background: rgba(155,185,85,0.15); color: #81b88b; }
.notice.err { background: rgba(239,68,68,0.15); color: #f48771; }
.fade-enter-active, .fade-leave-active { transition: opacity .2s; }
.fade-enter-from, .fade-leave-to { opacity: 0; }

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
.caret { width: 10px; color: #cccccc; }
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
.folder-name { color: #cccccc; overflow: hidden; text-overflow: ellipsis; }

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

/* status colors (VSCode Dark+) */
.s-M { color: #e2c08d; }   /* modified */
.s-A { color: #81b88b; }   /* added */
.s-D { color: #f48771; }   /* deleted */
.s-R { color: #73c991; }   /* renamed */
.s-C { color: #81b88b; }   /* copied */
.s-U { color: #f48771; }   /* conflict/unmerged */
.s-untracked { color: #81b88b; }

/* ---------- main / diff editor ---------- */
.main { flex: 1; min-width: 0; background: var(--bg-main); display: flex; flex-direction: column; overflow: hidden; }
.empty { margin: auto; text-align: center; color: #858585; padding: 60px 20px; }
.empty-big { font-size: 56px; color: #3c3c3c; margin-bottom: 12px; }

.diff-tabs {
  display: flex;
  align-items: center;
  background: #2d2d2d;
  border-bottom: 1px solid #1e1e1e;
  height: 35px;
  flex-shrink: 0;
}
.tab-side {
  display: flex;
  align-items: baseline;
  gap: 6px;
  padding: 0 16px;
  height: 35px;
  line-height: 35px;
  background: #1e1e1e;
  border-right: 1px solid #252526;
  min-width: 0;
}
.tab-name { color: #e0e0e0; font-size: 13px; }
.tab-name.deleted { color: #f48771; }
.tab-deleted { color: #f48771; font-size: 11px; }
.tab-side-label { color: #858585; font-size: 11px; }
.pathbar-deleted { color: #f48771; }
/* unsaved-edits indicator (VSCode: a white dot on the editor tab) */
.tab-name.dirty { font-style: italic; }
.dirty-dot {
  display: inline-block;
  width: 8px;
  height: 8px;
  background: #ffffff;
  border-radius: 50%;
  margin-left: 6px;
  vertical-align: middle;
}
.tab-divider { width: 1px; align-self: stretch; background: #252526; }
.diff-toggle { margin-left: auto; margin-right: 10px; display: flex; }
.diff-toggle button {
  background: #3c3c3c;
  color: #cccccc;
  border: 1px solid #3c3c3c;
  padding: 3px 10px;
  cursor: pointer;
  font-size: 12px;
}
.diff-toggle button:first-child { border-radius: 2px 0 0 2px; }
.diff-toggle button:last-child { border-radius: 0 2px 2px 0; border-left: none; }
.diff-toggle button.active { background: #0e639c; color: #fff; border-color: #0e639c; }
.diff-toggle button:hover:not(.active) { background: #4a4a4a; }

.diff-pathbar {
  padding: 4px 16px;
  background: #1e1e1e;
  border-bottom: 1px solid #252526;
  color: #858585;
  font-size: 11px;
  font-family: monospace;
  flex-shrink: 0;
}

/* diff table (VSCode diff editor colors) */
.d2h-wrap { flex: 1; min-height: 0; overflow: auto; }
table.d2h { border-collapse: collapse; width: 100%; font-family: "Menlo", "Consolas", monospace; font-size: 13px; color: #d4d4d4; }
table.d2h td { padding: 0 6px; white-space: pre; vertical-align: top; line-height: 1.6; text-align: left; }
/* editable right pane (Working Tree view): text caret, no focus ring */
table.d2h td.code.new[contenteditable="true"] { cursor: text; caret-color: #aeafad; }
table.d2h td.code.new[contenteditable="true"]:focus { outline: none; }
table.d2h td.ln {
  width: 48px;
  text-align: right;
  color: #858585;
  background: #1e1e1e;
  user-select: none;
  border-right: 1px solid #2d2d2d;
}
table.d2h td.code.old { border-right: 1px solid #2d2d2d; }

/* VSCode-style diagonal deletion hatch: painted on the column so it stays
   continuous across rows; only transparent (empty) cells reveal it — i.e. the
   missing side of a deleted file (right) or a new file (left). */
table.d2h col {
  background: repeating-linear-gradient(
    135deg,
    transparent 0,
    transparent 4px,
    rgba(255, 255, 255, 0.07) 4px,
    rgba(255, 255, 255, 0.07) 5px
  );
}
table.d2h td.ln.empty { background: transparent; }

tr.row-add td.code.new { background: rgba(155,185,85,0.12); box-shadow: inset 2px 0 0 #89b153; }
tr.row-add td.ln.new { background: rgba(155,185,85,0.12); }
tr.row-del td.code.old { background: rgba(239,68,68,0.12); box-shadow: inset 2px 0 0 #e0514f; }
tr.row-del td.ln.old { background: rgba(239,68,68,0.12); }
tr.row-mod td.code.old { background: rgba(239,68,68,0.12); box-shadow: inset 2px 0 0 #e0514f; }
tr.row-mod td.code.new { background: rgba(155,185,85,0.12); box-shadow: inset 2px 0 0 #89b153; }
tr.row-mod td.ln.old { background: rgba(239,68,68,0.12); }
tr.row-mod td.ln.new { background: rgba(155,185,85,0.12); }
tr.row-context td.code { background: #1e1e1e; }

/* collapsed unchanged regions (VSCode-style "N hidden lines" fold) */
tr.row-fold { cursor: pointer; }
tr.row-fold td.fold-cell {
  background: #252526;
  border-top: 1px solid #3c3c3c;
  border-bottom: 1px solid #3c3c3c;
  color: #858585;
  font-size: 12px;
  padding: 1px 6px;
  user-select: none;
  white-space: nowrap;
}
tr.row-fold:hover td.fold-cell { background: #2a2d2e; }
.fold-snowflake {
  background: #1e1e1e;
  border: 1px solid #3c3c3c;
  border-radius: 2px;
  color: #c5c5c5;
  cursor: pointer;
  font-size: 12px;
  line-height: 1;
  margin-right: 8px;
  padding: 1px 4px;
}
.fold-snowflake:hover { color: #3794ff; border-color: #3794ff; }
.fold-label { vertical-align: middle; }

/* ---------- status bar ---------- */
.status-bar {
  height: 22px;
  background: var(--bg-statusbar);
  color: #ffffff;
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0 8px;
  font-size: 12px;
  flex-shrink: 0;
}
.sb-left, .sb-right { display: flex; align-items: center; gap: 4px; }
.sb-item { padding: 0 4px; cursor: default; }
.sb-item:hover { background: rgba(255,255,255,0.12); }
.sb-branch { font-weight: 600; }
</style>
