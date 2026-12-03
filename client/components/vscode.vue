<template>
  <div class="vscode-app">
    <div class="vscode-body">
      <!-- VSCode activity bar (entries contributed by the view SFCs) -->
      <div class="activity-bar">
        <div v-for="item in activityItems" :key="item.id" class="ab-icon"
             :class="{ active: activity === item.id }" :title="item.title"
             @click="clickActivity(item.id)">
          <span class="codicon" :class="item.icon" aria-hidden="true"></span>
          <span v-if="item.badge && (totalChanges || (syncing && item.id === 'scm'))" class="ab-badge" :class="{ 'ab-badge-spin': syncing && item.id === 'scm' }">
            <template v-if="syncing && item.id === 'scm'"><span class="ab-spinner"></span></template>
            <template v-else>{{ totalChanges }}</template>
          </span>
        </div>
      </div>

      <!-- Source Control sidebar (SCM view) -->
      <SourceControl
        v-if="activity === 'scm'"
        :sidebar-width="sidebarWidth"
        :status="status"
        :selected="selected"
        :staged-rows="stagedTreeRows"
        :changes-rows="changesTreeRows"
        :view-as-tree="viewAsTree"
        :staged-open="stagedOpen"
        :changes-open="changesOpen"
        :commit-message="commitMessage"
        :syncing="syncing"
        @select="selectFile"
        @open="openFileForEdit"
        @stage="stageFile"
        @unstage="unstageFile"
        @stage-all="stageAll"
        @unstage-all="unstageAll"
        @discard="discardFile"
        @discard-all="discardAll"
        @commit="doCommit"
        @sync="syncChanges"
        @refresh="loadStatus"
        @generate="generateMessage"
        @toggle-view="toggleViewAsTree"
        @toggle-folder="toggleFolder"
        @staged-open="stagedOpen = $event"
        @changes-open="changesOpen = $event"
        @commit-message="commitMessage = $event"
      />

      <!-- Explorer placeholder sidebar -->
      <!-- Explorer sidebar (VSCode file tree) -->
      <Explorer
        v-else-if="activity === 'explorer'"
        :sidebar-width="sidebarWidth"
        :status="status"
        :editor-tabs="editorTabs"
        :selected="selected"
        :missing-paths="missingPaths"
        :refresh-key="explorerRefreshKey"
        :search-editor-active="searchEditorActive"
        @open-file="openFileForEdit"
        @open-created="openCreatedFile"
        @activate-tab="activateTab"
        @close-tab="closeTab"
        @new-untitled="newUntitledFile"
        @save-all="saveFile"
        @close-all="closeAllEditors"
        @refresh-status="loadStatus"
        @notice="showNotice"
      />

      <!-- Search sidebar (VSCode Search view) -->
      <Search
        v-else-if="activity === 'search' && settingsLoaded"
        :sidebar-width="sidebarWidth"
        :status="status"
        :open-paths="searchOpenPaths"
        :history="searchHistory"
        :details-open="searchDetailsOpen"
        :status-loaded="statusLoaded"
        :initial-state="searchSidebarState"
        @open-result="openSearchResult"
        @open-editor="openSearchEditorFromChild"
        @focus-path="searchFocusPath = $event"
        @history="searchHistory = $event"
        @details-open="searchDetailsOpen = !searchDetailsOpen"
        @state="searchSidebarState = $event"
        @after-mutation="afterMutation"
        @notice="showNotice"
      />

      <!-- vertical sash: drag to resize the sidebar (Source Control) -->
      <div class="sidebar-sash" v-if="activity === 'explorer' || activity === 'search' || activity === 'scm'" :class="{ active: sidebarResizing }" @mousedown="startSidebarResize"></div>

      <!-- editor / diff area -->
      <main class="main" :class="{ 'panel-maximized': panelOpen && panelMaximized }">
        <!-- Editor group: file tab + breadcrumb + content. Hidden as a whole
             when the bottom panel is maximized (VSCode hides the entire editor
             so the panel fills the area), and fully restored on unmaximize. -->
        <div class="editor-group">
        <!-- No editor at all: welcome page (a search editor is a tab too).
             Pinned/preview tabs count even if their active selection was lost
             (e.g. a closed diff after its git change disappeared). -->
        <Welcome v-if="!selected && !searchEditors.length && !plainTabs.length && !previewTab" @activity="setActivity" />
        <template v-else>
          <div class="diff-tabs">
            <OpenEditorTabs :tabs="editorTabs"
                            :selected="selected"
                            :is-dirty="isDirty"
                            :selected-deleted="selectedDeleted"
                            :missing-paths="missingPaths"
                            :status="status"
                            :search-editor-active="searchEditorActive"
                            @activate-tab="activateTab"
                            @close-tab="closeTab" />
            <ActionToolbar
              v-if="selected && !searchEditorActive && !isPlainFile"
              :show-whitespace="showWhitespace"
              :folds-collapsed="foldsCollapsed"
              @open-file="openFile"
              @goto-change="gotoChange"
              @toggle-whitespace="toggleWhitespace"
              @toggle-folds="toggleAllFolds" />
          </div>
          <!-- Search editor body (its tab lives in the shared tab strip) -->
          <SearchEditor v-if="activeSearchEditor"
                        :key="activeSearchEditor.id"
                        :query="activeSearchEditor.query"
                        :options="activeSearchEditor.options"
                        :results="activeSearchEditor.results"
                        @search="onSearchEditorRun"
                        @open-result="openSearchResult" />
          <template v-else-if="selected">
          <!-- file with no git changes: plain single editor (editable).
               The breadcrumb path bar lives inside each editor. -->
          <CodeEditor v-if="isPlainFile" :text="plainText" :path="selected.path"
                      :caret="plainCaret"
                      :selected-deleted="selectedDeleted"
                      :missing-paths="missingPaths"
                      @input="onPlainInput" @cursor="onEditorCursor"
                      @pick-file="pickPathFile" />
          <GitDiffEditor v-else
                         :rows="viewRows"
                         :edits="edits"
                         :sel-range="rightSelRange"
                         :left-pane-pct="leftPanePct"
                         :can-edit-right="canEditRight"
                         :active-block-g-idx="activeBlockGIdx"
                         :selected-path="selected.path"
                         :selected-deleted="selectedDeleted"
                         :missing-paths="missingPaths"
                         :loading="diffLoading"
                         :binary="!!(diff && diff.binary)"
                         :staged="!!selected.staged"
                         @fold-toggle="toggleFold"
                         @edit="onRightInput"
                         @right-focus="onRightFocus"
                         @right-blur="onRightBlur"
                         @right-cursor="onRightCursor"
                         @clear-selection="clearRightSelection"
                         @stage-block="stageBlock"
                         @revert-block="revertBlock"
                         @resize="leftPanePct = $event"
                         @pick-file="pickPathFile" />
          </template>
          <Welcome v-else @activity="setActivity" />
        </template>
        </div>

        <!-- Bottom panel: integrated terminal (Ctrl+J / Ctrl+`) -->
        <div v-if="panelOpen" class="panel-sash" :class="{ active: panelResizing }" @mousedown="startPanelResize"></div>
        <TerminalPanel
          v-if="panelOpen"
          :height="panelHeight"
          :maximized="panelMaximized"
          @close="togglePanel()"
          @toggle-maximize="togglePanelMaximized()" />
      </main>
    </div>

    <!-- VSCode status bar -->
    <StatusBar :status="status" :has-changes="hasChanges" :selected="selected"
               :blame-tooltip="blameTooltip" :blame-text="blameText"
               :cursor-line="cursorLine" :cursor-col="cursorCol"
               :file-language="fileLanguage" />

    <!-- Ctrl+P quick open (VSCode quick pick) -->
    <QuickOpen v-if="quickOpen" @close="quickOpen = false" @open-file="openFileForEdit" />

    <!-- Alt+Arrow held editor switcher (release Alt to commit) -->
    <EditorSwitcher v-if="editorSwitch.open"
                    :tabs="editorTabs"
                    :index="editorSwitch.index"
                    @hover="editorSwitch.index = $event"
                    @select="selectEditorSwitch"
                    @close="cancelEditorSwitch" />

    <!-- Global notification toast (visible from every sidebar/view). -->
    <transition name="fade">
      <div v-if="notice" class="notice global-notice" :class="notice.type">{{ notice.text }}</div>
    </transition>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import axios from "axios";
// Bottom panel (xterm.js PTY terminal) lives in its own SFC.
import TerminalPanel from "./TerminalPanel.vue";
// Source Control sidebar lives in its own SFC.
import SourceControl, { activity as scmActivity } from "./SourceControl.vue";
// Search sidebar lives in its own SFC.
import Search, { activity as searchActivity } from "./Search.vue";
// Explorer sidebar lives in its own SFC.
import Explorer, { activity as explorerActivity } from "./Explorer.vue";
// Plain (non-diff) code editor lives in its own SFC.
import CodeEditor from "./CodeEditor.vue";
// Side-by-side diff editor (breadcrumb + diff view) lives in its own SFC.
import GitDiffEditor from "./GitDiffEditor.vue";
// Diff editor action toolbar (top-right icon buttons) lives in its own SFC.
import ActionToolbar from "./ActionToolbar.vue";
// Empty-state (no file open) welcome page lives in its own SFC.
import Welcome from "./Welcome.vue";
// Bottom status bar lives in its own SFC.
import StatusBar from "./StatusBar.vue";
// Ctrl+P "Go to File" quick pick lives in its own SFC.
import QuickOpen from "./QuickOpen.vue";
// Alt+Arrow held editor switcher lives in its own SFC.
import EditorSwitcher from "./EditorSwitcher.vue";
// Search editor tab lives in its own SFC.
import SearchEditor from "./SearchEditor.vue";
// Editor tab strip lives in its own SFC.
import OpenEditorTabs from "./OpenEditorTabs.vue";
// VSCode-style extension host + language extensions (client/extensions).
import ExtensionHost from '../extensions/host.js';
import lean4 from '../extensions/lean4.js';
import javascript from '../extensions/javascript.js';

console.log('import vscode.vue');

// Shared tab semantics used by both the tab strip and Open Editors.
import { tabActive as sharedTabActive } from "../js/editorTabs.js";

const self = new Vue({
	data() {
		return {
			// Maximum entries in Open Editors (preview + pinned + search tabs).
			openEditorsLimit: 20,
			status: { branch: '', upstream: '', staged: [], changes: [], untracked: [], ahead: 0, behind: 0 },
			statusLoaded: false,
			selected: null,     // { path, staged }
			diff: null,
			diffLoading: false,
			stagedOpen: true,
			changesOpen: true,
			commitMessage: '',
			// Ctrl+P quick open (state/logic live in QuickOpen.vue)
			quickOpen: false,
			// Alt+Arrow switcher: open while Alt is held.
			editorSwitch: { open: false, index: 0, openedAt: 0 },
			notice: null,       // { text, type: 'ok'|'err' }
			expandedFolds: {},  // fold-key -> true for unfolded unchanged regions
			edits: {},          // diff.rows index -> edited text (right pane, unsaved)
			saving: false,
			viewAsTree: false,  // sidebar file list: flat list (false) vs folder tree (true)
			treeOpen: {},       // folder path -> false when collapsed (folders default open)
				activity: 'scm', // 'welcome' | 'explorer' | 'search' | 'scm'  (Source Control shown by default)
				// Activity-bar entries: each view SFC exports its own icon/title.
				activityItems: [explorerActivity, searchActivity, scmActivity],
				showWhitespace: false,
				changeIdx: -1,
				leftPanePct: 50,   // left pane width share, changed by dragging the splitter
				syncing: false,        // a "Sync Changes" push is in flight (button dims)
				activeBlockGIdx: null, // gIdx of the change block whose actions are shown (focused line)
				plainText: '',         // single-editor content (file with no git changes)
				plainCaret: null,      // { offset, end, nonce } request for CodeEditor.vue
				cursorSelectionEnd: 0,
				plainOriginal: '',     // content as loaded/saved (dirty check)
				cursorOffset: 0,       // caret offset in the plain editor (persisted)
				cursorLine: 1,         // status bar Ln/Col of the focused editor
				cursorCol: 1,
				blame: {},             // per-line blame: { [lineNo]: { author, time, summary } }
				pinnedPath: null,      // breadcrumb-picked file (may have no git changes)
				plainTabs: [],         // pinned (non-italic) editor tabs: [{ path }]
				previewTab: null,      // single italic preview tab: { path, staged }
				// Explorer tree state is owned by Explorer.vue.
				missingPaths: {},        // open editor path -> true when gone from disk
				explorerRefreshKey: 0,   // bump to ask Explorer.vue to reload its folders
				// Bottom panel (integrated terminal, Ctrl+J)
				panelOpen: false,
				panelHeight: 220,
				panelResizing: false,
				panelMaximized: false,
				sidebarWidth: 260,
				sidebarResizing: false,
				textSel: null,          // cross-row selection in the editable diff pane: { anchor, focus } gIdx
				settingsLoaded: false,  // true once api/settings.json has been applied
				settingsTimer: null,
				// Search view: the query/results state is owned by Search.vue; the
				// parent keeps the search editor tab, the hovered path (copy path),
				// the details toggle, and history (persisted).
				searchFocusPath: '',
				searchSidebarState: null,
				// Search editors are ordinary editor tabs, one per query:
				// [{ id, query, options, results }]
				searchEditors: [],
				searchEditorActiveId: null,
				searchEditorSeq: 0,
				searchDetailsOpen: false,
				searchHistory: [],
		};
	},

	computed: {
		totalChanges() {
			return this.status.staged.length + this.status.changes.length;
		},
		hasChanges() {
			return (this.status.staged.length + this.status.changes.length) > 0;
		},
		/* Blame entry for the line under the caret (nearest earlier line as fallback). */
		blameEntry() {
			const b = this.blame || {};
			if (b[this.cursorLine]) return b[this.cursorLine];
			for (let n = this.cursorLine - 1; n >= 1; n--) if (b[n]) return b[n];
			return null;
		},
		blameText() {
			const e = this.blameEntry;
			if (!e) return 'Not Committed Yet';
			// Uncommitted working-tree lines have no commit — no "(just now)" suffix.
			if (e.author === 'Not Committed Yet' || /^0+$/.test(e.commit || '')) return 'Not Committed Yet';
			return `${e.author || 'Unknown'} (${this.relTime(e.time)})`;
		},
		blameTooltip() {
			const e = this.blameEntry;
			if (!e) return 'No blame information';
			const when = e.time
				? new Date(e.time * 1000).toLocaleString('en-US', { dateStyle: 'long', timeStyle: 'short' })
				: '';
			return [`${e.author || 'Unknown'},  ${this.relTime(e.time)} (${when})`, '', e.summary || ''].join('\n');
		},
		foldsCollapsed() {
			const folds = (this.viewRows || []).filter(r => r.type === 'fold');
			return folds.length > 0 && folds.every(f => !f.expanded);
		},
		/* Rows painted as the cross-row selection in the right (editable) pane. */
		rightSelRange() {
			return this.selectionRange();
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
				// Keep `pad` context lines only next to a change. VSCode does not keep
				// context at the file start/end, so a run touching the first/last row
				// exposes that side fully (fold sits flush against the top/bottom).
				const atStart = i === 0;
				const atEnd = j === rows.length;
				const startPad = atStart ? 0 : pad;
				const endPad = atEnd ? 0 : pad;
				if (L <= startPad + endPad) {
					for (let k = 0; k < L; k++) out.push(row(run[k], i + k));
				} else {
					const key = 'fold-' + i;
					const expanded = !!this.expandedFolds[key];
					const hidden = run.slice(startPad, L - endPad);
					// A file that ends with a newline has an implicit trailing empty line;
					// VSCode counts it, so an unchanged run reaching EOF hides one more.
					const count = hidden.length + (atEnd ? 1 : 0);
					for (let k = 0; k < startPad; k++) out.push(row(run[k], i + k));
					out.push({ type: 'fold', key, count, expanded, hiddenRows: hidden });
					if (expanded) for (let k = 0; k < hidden.length; k++) out.push(row(hidden[k], i + startPad + k));
					for (let k = L - endPad; k < L; k++) out.push(row(run[k], i + k));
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
		/* A file with no git changes is opened as a plain single editor, not a diff. */
		isPlainFile() {
			return !!(this.selected && this.selected.plain);
		},
		/* Editor tab strip: one italic preview (diff) + any pinned plain files. */
		editorTabs() {
			const tabs = [];
			if (this.previewTab && this.previewTab.path) {
				tabs.push({ kind: 'preview', path: this.previewTab.path, staged: !!this.previewTab.staged });
			}
			for (const t of this.plainTabs) tabs.push({ kind: 'plain', path: t.path, untitled: !!t.untitled });
			// The search editor is a normal editor tab (VSCode "Search: …");
			// several can be open, one per distinct query.
			for (const se of this.searchEditors) {
				tabs.push({
					kind: 'search',
					id: se.id,
					path: se.id,
					label: `Search: ${String(se.query || '').trim()}`,
					active: se.id === this.searchEditorActiveId,
				});
			}
			return tabs;
		},
		activeSearchEditor() {
			return this.searchEditors.find((e) => e.id === this.searchEditorActiveId) || null;
		},
		searchEditorActive() {
			return !!this.activeSearchEditor;
		},
		/* Status bar language id, derived from the open file's extension. */
		fileLanguage() {
			const p = (this.selected && this.selected.path) || '';
			const ext = p.slice(p.lastIndexOf('.') + 1).toLowerCase();
			const map = {
				vue: 'vue', js: 'JavaScript', mjs: 'JavaScript', cjs: 'JavaScript',
				jsx: 'JavaScript', ts: 'TypeScript', tsx: 'TypeScript', json: 'JSON',
				css: 'CSS', scss: 'SCSS', html: 'HTML', md: 'Markdown',
				py: 'Python', sh: 'Shell Script', yml: 'YAML', yaml: 'YAML', sql: 'SQL',
				lean: 'lean',
			};
			return map[ext] || 'Plain Text';
		},
		/* File paths currently open in the editor (Search "only open editors"). */
			searchOpenPaths() {
				return this.editorTabs.filter((t) => t.kind !== 'search').map((t) => t.path);
			},
			/* The terminal prompt now comes from the real shell (xterm.js PTY),
		   which renders ~/.bashrc's colored PS1 (green user@host, blue cwd). */
		/* True when any right-pane cell has been edited since the last load/save,
		   i.e. an entry in `edits` differs from the row's original right text. */
		isDirty() {
			if (this.isPlainFile) return this.plainText !== this.plainOriginal;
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
			return this.viewAsTree ? this.flattenTree(this.compactTree(this.buildTree(this.status.staged)), 0) : [];
		},
		changesTreeRows() {
			return this.viewAsTree ? this.flattenTree(this.compactTree(this.buildTree(this.status.changes)), 0) : [];
		},
		/* UI state persisted to .vscode/frontend.json (gitignored). */
		persistentSettings() {
			return {
				activity: this.activity,
				panelOpen: this.panelOpen,
				panelHeight: this.panelHeight,
				panelMaximized: this.panelMaximized,
				sidebarWidth: this.sidebarWidth,
				viewAsTree: this.viewAsTree,
				showWhitespace: this.showWhitespace,
				foldsCollapsed: this.foldsCollapsed,
				stagedOpen: this.stagedOpen,
				changesOpen: this.changesOpen,
				leftPanePct: this.leftPanePct,
				searchHistory: this.searchHistory,
				previewFile: this.previewTab ? { path: this.previewTab.path, staged: !!this.previewTab.staged } : null,
				openFiles: this.plainTabs.filter((t) => !t.untitled).map((t) => t.path).filter((p) => !this.isCommitMsgPath(p)),
				activeTab: this.selected
					? { kind: this.selected.plain ? 'plain' : 'preview', path: this.selected.path }
					: null,
				// Search editors are tabs too: persist each query + its options
				// (results are re-run on restore).
				searchEditors: this.searchEditors.map((e) => ({
					id: e.id, query: e.query, options: e.options || {},
				})),
				searchEditorActiveId: this.searchEditorActiveId,
				searchDetailsOpen: this.searchDetailsOpen,
				searchSidebar: this.searchSidebarState || {},
				openCursorOffset: this.isPlainFile ? this.cursorOffset : 0,
			};
		},
	},

	watch: {
		/* Save (debounced) whenever one of the persisted settings changes. */
		persistentSettings: {
			deep: true,
			handler() {
				if (!this.settingsLoaded) return;
				clearTimeout(this.settingsTimer);
				this.settingsTimer = setTimeout(() => {
					axios.post('api/settings', this.persistentSettings).catch(() => {});
				}, 400);
			},
		},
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
					out.push({ kind: 'folder', name: n.name, path: n.path, depth, open: this.isFolderOpen(n.path) });
					if (this.isFolderOpen(n.path)) out.push(...this.flattenTree(n.children, depth + 1));
				}
			}
			return out;
		},
		/* Compact single-child folder chains into one breadcrumb row, matching
		   real VSCode: a folder with exactly one child that is itself a folder is
		   merged into the parent's label ("Lemma / Vector / Drop0 / eq"). The
		   resulting virtual node keeps the deepest folder's path so its open/
		   collapse state maps to a real key in `treeOpen`. */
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
					this.statusLoaded = true;
					const sel = this.selected;
					const stillThere = sel && (
						(sel.staged && data.staged.some((f) => f.path === sel.path)) ||
						(!sel.staged && data.changes.some((f) => f.path === sel.path))
					);
					// A file picked from the breadcrumb may have no pending changes; keep it.
					// On first load (no selection yet) stay on the empty welcome page —
					// don't auto-open a comparative view.
					if (sel && !stillThere && sel.path !== this.pinnedPath) {
						const first = data.changes[0] || data.staged[0];
						if (first) { this.selectFile(first, !!first.staged); }
						else {
							// The diff preview no longer exists. Drop that stale preview
							// and fall back to the first pinned file/search tab, if any.
							if (!sel.plain && this.previewTab && this.previewTab.path === sel.path)
								this.previewTab = null;
							this.selected = null;
							this.diff = null;
							this.activateFirstOpenEditor();
						}
					}
				}
			} catch (e) { /* keep previous status; transient */ }
			this.refreshMissingPaths();
		},

		async loadDiff() {
			if (!this.selected) { this.diff = null; this.edits = {}; this.activeBlockGIdx = null; return; }
			this.diffLoading = true;
			this.expandedFolds = {};
			this.edits = {}; // discard unsaved in-DOM edits; fresh diff from disk
			this.activeBlockGIdx = null;
			this.cursorLine = 1;
			this.cursorCol = 1;
			this.plainCaret = null;
			this.loadBlame();
			if (this.selected.plain) {
				// No git changes → plain single-editor view: load the worktree file.
				this.diff = null;
				// Untitled buffers live in memory only (no disk read).
				if (this.selected.untitled) {
					const t = this.plainTabs.find((x) => x.untitled && x.path === this.selected.path);
					this.plainText = t ? t.text : '';
					this.plainOriginal = this.plainText;
					this.diffLoading = false;
					this.requestPlainCaret(0);
					return;
				}
				this.plainText = '';
				this.plainOriginal = '';
				try {
					const { data } = await axios.get('api/git/file.json', { params: { path: this.selected.path } });
					if (data && data.ok) {
						if (this.missingPaths[this.selected.path]) {
							const m = { ...this.missingPaths };
							delete m[this.selected.path];
							this.missingPaths = m;
						}
						this.plainText = data.content;
						this.plainOriginal = data.content;
						// Restore the saved caret position once the editor has the text.
						if (this._pendingCursorOffset != null) {
							const off = this._pendingCursorOffset;
							this._pendingCursorOffset = null;
							this.requestPlainCaret(off);
						}
					}
				} catch (e) {
					this.plainText = '';
					this.plainOriginal = '';
					// Gone from disk → strike the tab/breadcrumb (VSCode behavior).
					this.missingPaths = { ...this.missingPaths, [this.selected.path]: true };
				} finally {
					this.diffLoading = false;
				}
				return;
			}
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
			if (!f) return;
			// Untracked files have no baseline to compare against — open them as
			// a normal editable file instead of a diff.
			if (f.untracked) { this.openFileForEdit(f); return; }
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.stashUntitled();
			this.restorePanelForEditor();
			this.searchEditorActiveId = null;
			this.pinnedPath = null;
			this.previewTab = { path: f.path, staged: !!staged };
			this.selected = { path: f.path, staged: !!staged };
			this.trimOpenEditors();
			this.loadDiff();
		},
		setView(staged) {
			if (!this.selected) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch view?')) return;
			this.pinnedPath = null;
			this.selected = { ...this.selected, staged };
			this.loadDiff();
		},
		/* SCM "Open File": open the file itself in a plain editor (not a diff). */
		openFileForEdit(f) {
			if (!f) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.restorePanelForEditor();
			this.openPlainTab(f.path);
		},
		/* Open (or focus) a pinned, non-italic tab for a plain editable file. */
		openPlainTab(path, cursorOffset = 0) {
			if (!path) return;
			this.stashUntitled();
			// Any file editor wins over the search editor that may be showing.
			this.searchEditorActiveId = null;
			if (this.isUntitledPath(path)) { this.activateUntitled(path); return; }
			if (!this.plainTabs.some((t) => t.path === path)) this.plainTabs.push({ path });
			this.pinnedPath = path;
			this.cursorOffset = 0;
			this._pendingCursorOffset = cursorOffset;
			this.selected = { path, staged: false, plain: true };
			this.trimOpenEditors();
			return this.loadDiff();
		},
		/* Explorer.vue created a new file: open it without a switch-file prompt. */
		openCreatedFile(path) {
			this.restorePanelForEditor();
			return this.openPlainTab(path);
		},
		/* Deleted-on-disk detection for open editors (VSCode strikes their names). */
		async refreshMissingPaths() {
			const paths = Array.from(new Set(
				this.editorTabs.map((t) => t.path)
					.concat(this.selected ? [this.selected.path] : [])
					.filter((p) => p && !this.isUntitledPath(p)),
			));
			if (!paths.length) {
				if (Object.keys(this.missingPaths).length) this.missingPaths = {};
				return;
			}
			try {
				const { data } = await axios.post('api/exists.json', { paths });
				const missing = {};
				for (const p of paths) {
					if (data && data.exists && data.exists[p] === false) missing[p] = true;
				}
				this.missingPaths = missing;
			} catch { /* transient — keep the previous state */ }
		},
		/* ---- Untitled editors (Open Editors: New Untitled Text File) ---- */
		isUntitledPath(p) {
			return this.plainTabs.some((t) => t.untitled && t.path === p);
		},
		stashUntitled() {
			const sel = this.selected;
			if (!sel || !sel.untitled) return;
			const t = this.plainTabs.find((x) => x.path === sel.path);
			if (t) t.text = this.plainText;
		},
		newUntitledFile() {
			this.stashUntitled();
			let n = 1;
			while (this.plainTabs.some((t) => t.path === `Untitled-${n}`)) n++;
			const name = `Untitled-${n}`;
			this.plainTabs.push({ path: name, untitled: true, text: '' });
			this.activateUntitled(name);
			this.trimOpenEditors();
		},
		activateUntitled(name) {
			const t = this.plainTabs.find((x) => x.path === name);
			this.pinnedPath = name;
			this.cursorOffset = 0;
			this._pendingCursorOffset = 0;
			this.selected = { path: name, staged: false, plain: true, untitled: true };
			this.plainText = t ? t.text : '';
			this.plainOriginal = this.plainText;
			this.diff = null;
			this.diffLoading = false;
			this.edits = {};
			this.requestPlainCaret(this.plainText.length);
		},
		async saveUntitled() {
			const suggested = this.selected.path.endsWith('.txt') ? this.selected.path : `${this.selected.path}.txt`;
			const input = window.prompt('Save as (relative to repo root):', suggested);
			if (input == null) return;
			const p = input.trim().replace(/^\.?\//, '');
			if (!p) return;
			try {
				const data = await this.post('write', { path: p, content: this.plainText });
				if (!data.ok) { this.showNotice(data.error || 'save failed', 'err'); return; }
				const t = this.plainTabs.find((x) => x.untitled && x.path === this.selected.path);
				if (t) { t.path = p; t.untitled = false; delete t.text; }
				this.pinnedPath = p;
				this.selected = { path: p, staged: false, plain: true };
				this.plainOriginal = this.plainText;
				this.showNotice(`Saved ${this.baseName(p)}`, 'ok');
				await this.loadStatus();
				this.explorerRefreshKey++;
			} catch (e) {
				this.showNotice(`save failed: ${String(e?.message || e)}`, 'err');
			}
		},
		closeAllEditors() {
			if (this.isDirty && !confirm('You have unsaved changes. Close all editors?')) return;
			this.stashUntitled();
			this.previewTab = null;
			this.plainTabs = [];
			this.searchEditors = [];
			this.searchEditorActiveId = null;
			this.pinnedPath = null;
			this.selected = null;
			this.diff = null;
			this.diffLoading = false;
			this.plainText = '';
			this.plainOriginal = '';
			this.edits = {};
			this.expandedFolds = {};
		},
		tabActive(tab) {
			return sharedTabActive(tab, this.selected, this.searchEditorActive);
		},
		/* Keep Open Editors at most `openEditorsLimit`. editorTabs order is
		   oldest-first, so evict from the front; never close the tab being
		   activated. Returns evicted tab keys. */
		trimOpenEditors() {
			const limit = this.openEditorsLimit;
			let excess = this.editorTabs.length - limit;
			if (excess <= 0) return [];
			const activeKey = this.activeSearchEditor
				? `search:${this.searchEditorActiveId}`
				: (this.selected ? `${this.selected.plain ? 'plain' : 'preview'}:${this.selected.path}` : '');
			const removed = [];
			const candidates = this.editorTabs.slice();
			for (const tab of candidates) {
				if (excess <= 0) break;
				const key = `${tab.kind}:${tab.kind === 'search' ? tab.id : tab.path}`;
				if (key === activeKey) continue;
				if (tab.kind === 'plain') {
					this.plainTabs = this.plainTabs.filter((t) => t.path !== tab.path);
				} else if (tab.kind === 'search') {
					this.searchEditors = this.searchEditors.filter((e) => e.id !== tab.id);
				} else if (this.previewTab && this.previewTab.path === tab.path) {
					this.previewTab = null;
				}
				removed.push(key);
				excess--;
			}
			return removed;
		},
		/* Reveal the first Open Editors entry when tab state exists but no
		   editor is active. editorTabs orders the preview first, then pinned
		   files, then search editors, matching the Open Editors list. */
		activateFirstOpenEditor() {
			const first = this.editorTabs[0];
			if (!first) return;
			if (first.kind === 'search') {
				this.searchEditorActiveId = first.id;
				return;
			}
			this.searchEditorActiveId = null;
			if (first.kind === 'plain') { this.openPlainTab(first.path); return; }
			this.pinnedPath = null;
			this.selected = { path: first.path, staged: !!first.staged };
			this.loadDiff();
		},
		activateTab(tab) {
			if (!tab) return;
			if (tab.kind === 'search') {
				if (this.searchEditorActiveId !== tab.id) {
					this.searchEditorActiveId = tab.id;
					this.restorePanelForEditor();
				}
				return;
			}
			// Returning from a search editor to the file that is still selected:
			// just show it again, keeping its unsaved edits.
			if (this.searchEditorActive) {
				const same = this.selected && this.selected.path === tab.path &&
					(tab.kind === 'plain' ? !!this.selected.plain : !this.selected.plain);
				if (same) { this.searchEditorActiveId = null; return; }
			}
			if (this.tabActive(tab)) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.searchEditorActiveId = null;
			this.stashUntitled();
			if (tab.kind === 'plain') { this.openPlainTab(tab.path); return; }
			this.pinnedPath = null;
			this.cursorOffset = 0;
			this._pendingCursorOffset = null;
			this.selected = { path: tab.path, staged: !!tab.staged };
			this.loadDiff();
		},
		closeTab(tab) {
			if (!tab) return;
			if (tab.kind === 'search') { this.closeSearchTab(tab); return; }
			if (!this.tabActive(tab)) {
				if (tab.kind === 'plain') this.plainTabs = this.plainTabs.filter((t) => t.path !== tab.path);
				else if (this.previewTab && this.previewTab.path === tab.path) this.previewTab = null;
				return;
			}
			this.closeFile();
		},
		/* Close one search editor tab; the tab to its left becomes active. */
		closeSearchTab(tab) {
			const id = tab && tab.id;
			const tabs = this.editorTabs.slice();
			const idx = tabs.findIndex((t) => t.kind === 'search' && t.id === id);
			this.searchEditors = this.searchEditors.filter((e) => e.id !== id);
			if (this.searchEditorActiveId !== id) return;
			this.searchEditorActiveId = null;
			const prev = idx > 0 ? tabs[idx - 1] : null;
			const next = prev || tabs.find((t) => t.kind !== 'search');
			if (next && next.kind === 'search') this.searchEditorActiveId = next.id;
			else if (!this.selected && next) this.activateTab(next);
		},

		pickPathFile(name) {
			if (!this.selected) return;
			const p = name;
			if (p === this.selected.path) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.pinnedPath = p;
			// No git baseline (unknown or untracked) → plain editable editor.
			const inStaged = this.status.staged.some((f) => f.path === p);
			const entry = [...this.status.changes, ...this.status.staged].find((f) => f.path === p);
			const plain = !entry || !!entry.untracked;
			if (plain) { this.openPlainTab(p); return; }
			this.cursorOffset = 0;
			this._pendingCursorOffset = null;
			this.previewTab = { path: p, staged: (inStaged && !entry) };
			this.selected = { path: p, staged: (inStaged && !entry) };
			this.loadDiff();
		},

		/* ---- actions (POST to api/git/*) ---- */
		/* ---- bottom panel: integrated terminal ---- */
		startSidebarResize(e) {
			const startX = e.clientX;
			const startW = this.sidebarWidth;
			this.sidebarResizing = true;
			const onMove = (ev) => {
				const w = startW + (ev.clientX - startX);
				this.sidebarWidth = Math.max(200, Math.min(w, 600));
			};
			const onUp = () => {
				this.sidebarResizing = false;
				window.removeEventListener('mousemove', onMove);
				window.removeEventListener('mouseup', onUp);
			};
			window.addEventListener('mousemove', onMove);
			window.addEventListener('mouseup', onUp);
			e.preventDefault();
		},
		async loadSettings() {
			const keys = ['activity', 'panelOpen', 'panelHeight', 'panelMaximized', 'sidebarWidth', 'viewAsTree', 'showWhitespace', 'foldsCollapsed', 'stagedOpen', 'changesOpen', 'leftPanePct', 'searchHistory', 'searchDetailsOpen'];
			try {
				const { data } = await axios.get('api/settings.json');
				const s = (data && data.settings) || {};
				for (const k of keys) if (s[k] !== undefined) this[k] = s[k];
				this.searchSidebarState = s.searchSidebar && typeof s.searchSidebar === 'object'
					? s.searchSidebar : null;
				// Restore the editor tabs: one italic preview (diff) plus pinned files.
				const pf = s.previewFile;
				this.previewTab = pf && pf.path ? { path: pf.path, staged: !!pf.staged } : null;
				this.plainTabs = Array.isArray(s.openFiles)
					? s.openFiles.filter((p) => typeof p === 'string' && p && !this.isCommitMsgPath(p)).map((p) => ({ path: p }))
					: [];
				const act = s.activeTab;
				if (act && act.kind === 'plain' && act.path && this.plainTabs.some((t) => t.path === act.path)) {
					this.pinnedPath = act.path;
					this.selected = { path: act.path, staged: false, plain: true };
					this._pendingCursorOffset = Number(s.openCursorOffset) || 0;
					this.loadDiff();
				} else if (this.previewTab) {
					this.selected = { path: this.previewTab.path, staged: !!this.previewTab.staged };
					this.loadDiff();
				}
				// Restore the search editor tabs (query + options), re-running
				// each saved search so its results are there again.
				const ses = Array.isArray(s.searchEditors) ? s.searchEditors : [];
				this.searchEditors = ses
					.filter((e) => e && typeof e.query === 'string' && e.query.trim())
					.map((e, i) => ({
						id: (typeof e.id === 'string' && e.id) ? e.id : `se-${i + 1}`,
						query: e.query,
						options: e.options || {},
						results: null,
					}));
				this.searchEditorSeq = this.searchEditors
					.reduce((n, e) => Math.max(n, Number(String(e.id).replace(/^se-/, '')) || 0), 0);
				const activeSid = s.searchEditorActiveId;
				this.searchEditorActiveId = this.searchEditors.some((e) => e.id === activeSid) ? activeSid : null;
				// A saved session can have tabs but no active selection (activeTab
				// null, or a stale preview). Activate the first tab instead of
				// leaving the welcome page up with a non-empty Open Editors list.
				if (!this.selected && !this.activeSearchEditor && this.editorTabs.length)
					this.activateFirstOpenEditor();
				this.trimOpenEditors();
				for (const e of this.searchEditors) this.runSearchEditorQuery(e.id);
			} catch { /* file missing / invalid → keep defaults */ }
			this.settingsLoaded = true;
		},
		startPanelResize(e) {
			const startY = e.clientY;
			let startH = this.panelHeight;
			if (this.panelMaximized) {
				const el = this.$el.querySelector('.panel');
				startH = el ? el.offsetHeight : this.panelHeight;
				this.panelMaximized = false;
				this.panelHeight = startH;
			}
			this.panelResizing = true;
			const onMove = (ev) => {
				const h = startH + (startY - ev.clientY);
				this.panelHeight = Math.max(60, Math.min(h, window.innerHeight - 120));
			};
			const onUp = () => {
				this.panelResizing = false;
				window.removeEventListener('mousemove', onMove);
				window.removeEventListener('mouseup', onUp);
			};
			window.addEventListener('mousemove', onMove);
			window.addEventListener('mouseup', onUp);
			e.preventDefault();
		},
		togglePanelMaximized() {
			this.panelMaximized = !this.panelMaximized;
		},
		/* Opening a file while the panel is maximized must reveal the editor
		   (real VSCode restores the editor area when a file is opened). The
		   terminal stays open at its normal size. */
		restorePanelForEditor() {
			if (!this.panelOpen || !this.panelMaximized) return;
			this.panelMaximized = false;
		},
		/* Open/close the bottom panel. The terminal panel is mounted only while
		   open, so opening creates the PTY shell and closing frees it. */
		togglePanel() {
			this.panelOpen = !this.panelOpen;
		},

		/* ---- Alt+Arrow editor switcher ---- */
		openEditorSwitch(previous = false) {
			const tabs = this.editorTabs;
			if (!tabs.length) return;
			this.quickOpen = false;
			clearTimeout(this._editorSwitchCommitTimer);
			this._editorSwitchCommitTimer = null;
			if (!this.editorSwitch.open) {
				// Anchor to the tab the user actually sees active. This also avoids
				// restarting at the same index if selected/search state is briefly
				// stale while an editor is loading.
				let activeIdx = -1;
				const strip = this.$el && this.$el.querySelector('.tabs-strip');
				if (strip) {
					activeIdx = Array.from(strip.children)
						.findIndex((el) => el.classList && el.classList.contains('active'));
				}
				if (activeIdx < 0) {
					activeIdx = tabs.findIndex((t) => (t.kind === 'search'
						? t.id === this.searchEditorActiveId
						: this.selected && t.path === this.selected.path &&
							(t.kind === 'plain') === !!this.selected.plain));
				}
				// First arrow press selects the neighbouring entry.
				this.editorSwitch.index = activeIdx < 0 ? 0 : (activeIdx + (previous ? -1 : 1) + tabs.length) % tabs.length;
				this.editorSwitch.openedAt = Date.now();
				this.editorSwitch.open = true;
			} else {
				this.advanceEditorSwitch(previous ? -1 : 1);
			}
		},
		advanceEditorSwitch(delta) {
			const n = this.editorTabs.length;
			if (!n) return;
			this.editorSwitch.index = (this.editorSwitch.index + delta + n) % n;
		},
		selectEditorSwitch(i = this.editorSwitch.index) {
			clearTimeout(this._editorSwitchCommitTimer);
			this._editorSwitchCommitTimer = null;
			const tab = this.editorTabs[i];
			this.editorSwitch.open = false;
			if (tab) this.activateTab(tab);
		},
		commitEditorSwitch() {
			if (!this.editorSwitch.open) return;
			// A quick Alt tap would otherwise hide the menu between keydown and
			// keyup. Keep the target visible briefly before activating it.
			const remaining = 1200 - (Date.now() - (this.editorSwitch.openedAt || 0));
			if (remaining > 0) {
				clearTimeout(this._editorSwitchCommitTimer);
				this._editorSwitchCommitTimer = setTimeout(() => {
					this._editorSwitchCommitTimer = null;
					this.selectEditorSwitch();
				}, remaining);
				return;
			}
			this.selectEditorSwitch();
		},
		cancelEditorSwitch() {
			clearTimeout(this._editorSwitchCommitTimer);
			this._editorSwitchCommitTimer = null;
			this.editorSwitch.open = false;
		},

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
			const target = f && f.directory ? `folder "${f.path}" and all its contents` : `"${f.path}"`;
			if (!confirm(`Discard changes to ${target}? This cannot be undone.`)) return;
			this.runAction(this.post('discard', { path: f.path }), 'discard');
		},
		discardAll() {
			if (!confirm('Discard ALL uncommitted working tree changes? This cannot be undone.')) return;
			this.runAction(this.post('discard', { all: true }), 'discard all');
		},

		/* First row of a contiguous change block (add/del/mod) — shows the block actions. */
		/* Show the block actions for exactly one block: the one that owns the line
		   focused in the right (Working Tree) pane. */
		onRightFocus(item) {
			const rows = (this.diff && this.diff.rows) || [];
			if (!item || item.row.kind === 'context') { this.activeBlockGIdx = null; return; }
			let g = item.gIdx;
			while (g > 0 && rows[g - 1] && rows[g - 1].kind !== 'context') g--;
			this.activeBlockGIdx = g;
		},
		onRightBlur() {
			// Focus may move to another editable cell (whose @focus updates the
			// block) — only clear when nothing editable is focused any more.
			setTimeout(() => {
				const el = document.activeElement;
				if (!(el && el.matches && el.matches('td.code.new[contenteditable="true"]'))) {
					this.activeBlockGIdx = null;
				}
			}, 0);
		},
		stageBlock() { const f = this.selectedEntry; if (f) this.stageFile(f); },
		revertBlock() { const f = this.selectedEntry; if (f) this.discardFile(f); },

		generateMessage() {
			const files = (this.status.staged.length ? this.status.staged : this.status.changes)
				.map((f) => this.baseName(f.path));
			const n = files.length;
			if (!n) { this.showNotice('No changes to generate a message from', 'err'); return; }
			const list = files.slice(0, 3).join(', ') + (n > 3 ? ` +${n - 3}` : '');
			this.commitMessage = `Update ${list}`;
		},

		/* Source Control "Sync Changes" button: push the outgoing commits. */
		async syncChanges() {
			// Re-entry guard; the button is also `disabled` while this runs.
			if (this.syncing) return;
			this.syncing = true;
			try {
				const p = await this.post('push');
				this.showNotice(p.ok ? 'Pushed to remote' : (p.error || 'push failed'), p.ok ? 'ok' : 'err');
			} catch (e) {
				this.showNotice(`sync failed: ${String(e?.message || e)}`, 'err');
			} finally {
				this.syncing = false;
			}
			await this.afterMutation();
		},

		async doCommit(mode = 'commit') {
			const msg = this.commitMessage.trim();
			if (!msg) {
				// Like `git commit` / VSCode: open a temporary COMMIT_EDITMSG editor.
				try {
					const { data } = await axios.get('api/git/commit-msg.json');
					if (data && data.ok) {
						this.openFileForEdit({ path: data.path });
						return;
					}
				} catch (e) { /* fall through */ }
				this.showNotice('Please enter a commit message', 'err');
				return;
			}
			try {
				if (mode !== 'amend' && !this.status.staged.length) {
					const s = await this.post('stage', { all: true });
					if (!s.ok) { this.showNotice(s.error || 'stage failed', 'err'); return; }
				}
				const data = await this.post('commit', { message: msg, amend: mode === 'amend' });
				if (!data.ok) { this.showNotice(data.error || 'commit failed', 'err'); await this.afterMutation(); return; }
				this.commitMessage = '';
				// Reset the temporary message file so the next commit starts fresh.
				this.post('write', { path: '.git/COMMIT_EDITMSG', content: '' }).catch(() => {});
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

		/* ---- Ctrl+P quick open (VSCode "Go to File") ----
		   The overlay, file cache and filtering live in QuickOpen.vue; the parent
		   only toggles it (Ctrl+P) and opens the picked file. */

		toggleFold(key) {
			this.expandedFolds = { ...this.expandedFolds, [key]: !this.expandedFolds[key] };
		},

		/* ---- editable right pane (VSCode-style) ----
		   The right-side cells are contenteditable. Cell text is driven by the
		   row's original text in the template (so typing never re-renders and the
		   cursor never jumps); edits are tracked in `edits[gIdx]` purely for dirty
		   detection, save reconstruction, and restoring after a fold re-render. */
		onRightInput(item, e) {
			this.clearRightSelection();
			this.edits[item.gIdx] = e.target.innerText;
		},
		/* Cross-row text selection in the editable right pane. Each line is its
		   own contenteditable cell, so the browser cannot extend a native
		   selection across lines; track the row range here instead and paint it
		   with the .text-sel class (Shift+ArrowUp/Down, Ctrl+C copies).
		   If the caret sat at the end of the anchor line, that line is excluded
		   (like a native selection that only spans the line break). */
		rowRightText(gIdx) {
			const r = this.diff && this.diff.rows && this.diff.rows[gIdx];
			if (!r || !r.right) return '';
			return Object.prototype.hasOwnProperty.call(this.edits, gIdx) ? this.edits[gIdx] : r.right.text;
		},
		selectionRange() {
			const s = this.textSel;
			if (!s) return null;
			let lo = Math.min(s.anchor, s.focus);
			let hi = Math.max(s.anchor, s.focus);
			if (s.anchorOff >= this.rowRightText(s.anchor).length) {
				if (s.anchor < s.focus) lo = s.anchor + 1;
				else if (s.anchor > s.focus) hi = s.anchor - 1;
			}
			return lo <= hi ? { lo, hi } : null;
		},
		clearRightSelection() {
			this.textSel = null;
		},
		extendRightSelection(el, dir) {
			const cells = Array.from(this.$el.querySelectorAll('td.code.new[contenteditable="true"]'));
			const idx = cells.indexOf(el);
			const target = cells[idx + dir];
			if (idx < 0 || !target) return;
			const anchor = this.textSel ? this.textSel.anchor : Number(el.dataset.rowIdx);
			const anchorOff = this.textSel ? this.textSel.anchorOff : this.getCaretOffset(el);
			const focus = Number(target.dataset.rowIdx);
			if (Number.isNaN(anchor) || Number.isNaN(focus)) return;
			this.textSel = { anchor, anchorOff, focus };
			target.focus();
			requestAnimationFrame(() => this.setCaretOffset(target, target.textContent.length));
		},
		copySelectedRows() {
			const range = this.selectionRange();
			if (!range) return;
			const lines = [];
			const rows = (this.diff && this.diff.rows) || [];
			for (let i = range.lo; i <= range.hi; i++) {
				if (!rows[i] || !rows[i].right) continue;
				lines.push(this.rowRightText(i));
			}
			const text = lines.join('\n');
			if (navigator.clipboard && navigator.clipboard.writeText) {
				navigator.clipboard.writeText(text).catch(() => this.copyTextFallback(text, () => {}));
			} else {
				this.copyTextFallback(text, () => {});
			}
		},
		async saveFile() {
			if (this.selected && this.selected.untitled) { await this.saveUntitled(); return; }
			if (!this.isDirty || this.saving) return;
			this.saving = true;
			// Preserve caret/selection across the save (the content stays put).
			const selStart = this.cursorOffset || 0;
			const selEnd = this.cursorSelectionEnd || selStart;
			try {
				let content;
				if (this.isPlainFile) {
					content = this.plainText;
				} else {
					const rows = (this.diff && this.diff.rows) || [];
					const lines = [];
					rows.forEach((r, gIdx) => {
						if (r.right) {
							lines.push(Object.prototype.hasOwnProperty.call(this.edits, gIdx)
								? this.edits[gIdx]
								: r.right.text);
						}
					});
					content = lines.join('\n');
				}
				const data = await this.post('write', { path: this.selected.path, content });
				if (!data.ok) { this.showNotice(data.error || 'save failed', 'err'); return; }
				if (this.isPlainFile) this.plainOriginal = this.plainText;
				// Saving the temporary commit-message file feeds the SCM input.
				if (this.isCommitMsgPath(this.selected.path)) {
					const m = this.commitMessageFromEditorText(this.plainText);
					if (m) {
						this.commitMessage = m;
						this.showNotice('Commit message ready — click ✓ Commit.', 'ok');
					}
				}
				this.edits = {};
				this.showNotice(`Saved ${this.baseName(this.selected.path)}`, 'ok');
				if (this.isPlainFile) {
					// Refresh SCM state only — don't reload the editor content.
					await this.loadStatus();
					this.requestPlainCaret(selStart, selEnd);
				} else {
					await this.afterMutation();
				}
			} catch (e) {
				this.showNotice(`save failed: ${String(e?.message || e)}`, 'err');
			} finally {
				this.saving = false;
			}
		},
		onPlainInput(value) {
			this.plainText = value;
		},
		/* CodeEditor.vue reports the caret position and selection range. */
		onEditorCursor({ offset, from, to, line, col }) {
			this.cursorOffset = offset;
			this.cursorSelectionEnd = to;
			this.cursorLine = line;
			this.cursorCol = col;
		},
		/* Ask CodeEditor.vue to focus and place the caret/selection. */
		requestPlainCaret(offset = 0, end = offset) {
			this.plainCaret = {
				offset, end,
				nonce: (this._plainCaretNonce = (this._plainCaretNonce || 0) + 1),
			};
		},
		/* Status bar Ln/Col while the caret is in an editable diff cell. */
		onRightCursor(item) {
			const r = item && item.row && item.row.right;
			if (r && r.no != null) this.cursorLine = r.no;
			const sel = window.getSelection();
			if (sel && sel.rangeCount) {
				const node = sel.anchorNode;
				if (node && node.nodeType === 3) this.cursorCol = sel.anchorOffset + 1;
				else if (node && node.nodeType === 1) this.cursorCol = (sel.anchorOffset || 0) + 1;
			}
		},
		/* Extension host API (client/extensions). */
		extensionContext() {
				return {
					languageId: this.fileLanguage,
					path: this.selected && this.selected.path,
					getCurrentLine: () => this.currentEditorLine(),
					openFile: (rel) => this.openExtensionFile(rel),
					openLeanModule: (name) => this.openLeanModule(name),
					showError: (text) => this.showNotice(text, 'err'),
				};
			},
			/* Text of the line the caret sits on: the plain CodeMirror editor or
			   the focused editable diff cell. */
			currentEditorLine() {
				const ae = document.activeElement;
				if (this.isPlainFile) {
					return this.lineAtOffset(this.plainText || '', this.cursorOffset || 0);
				}
				if (ae && ae.matches && ae.matches('td.code.new[contenteditable="true"]')) {
					return ae.textContent || '';
				}
				return '';
			},
			lineAtOffset(text, pos) {
				const start = text.lastIndexOf('\n', Math.max(0, pos - 1)) + 1;
				let end = text.indexOf('\n', pos);
				if (end < 0) end = text.length;
				return text.slice(start, end);
			},
			/* Open a repo-relative file contributed by an extension as a plain
			   (editable) editor. Returns false when the file does not exist. */
			async openExtensionFile(rel) {
				try {
					const { data } = await axios.get('api/git/file.json', { params: { path: rel } });
					if (!data || !data.ok) return false;
				} catch (e) {
					return false;
				}
				this.openFileForEdit({ path: rel });
				return true;
			},
			/* Resolve a Lean import to a source file — this project first, then
			   Lake dependencies under .lake/packages (e.g. Mathlib). */
			async openLeanModule(moduleName) {
				try {
					const { data } = await axios.get('api/lean/module.json', { params: { name: moduleName } });
					if (!data || !data.ok || !data.path) return false;
					this.openFileForEdit({ path: data.path });
					return true;
				} catch (e) {
					return false;
				}
			},
			relTime(sec) {
			if (!sec) return 'unknown';
			const diff = Math.max(0, Math.floor(Date.now() / 1000) - sec);
			if (diff < 60) return 'just now';
			const m = Math.floor(diff / 60);
			if (m < 60) return `${m} minute${m === 1 ? '' : 's'} ago`;
			const h = Math.floor(m / 60);
			if (h < 24) return `${h} hour${h === 1 ? '' : 's'} ago`;
			const d = Math.floor(h / 24);
			if (d < 30) return `${d} day${d === 1 ? '' : 's'} ago`;
			const mo = Math.floor(d / 30);
			if (mo < 12) return `${mo} month${mo === 1 ? '' : 's'} ago`;
			const y = Math.floor(mo / 12);
			return `${y} year${y === 1 ? '' : 's'} ago`;
		},
		async loadBlame() {
			this.blame = {};
			if (!this.selected) return;
			try {
				const { data } = await axios.get('api/git/blame.json', { params: { path: this.selected.path } });
				if (data && data.ok) this.blame = data.lines || {};
			} catch (e) {
				this.blame = {};
			}
		},
		setActivity(name) {
				this.activity = name;
			},
			clickActivity(name) {
				// Clicking the active activity-bar icon toggles the side bar (like Ctrl+B);
				// clicking another icon switches views. Keyboard shortcuts keep using
				// setActivity() so they never close the view they are opening.
				if (this.activity === name) this.toggleSidebar();
				else this.setActivity(name);
			},
			toggleSidebar() {
				// VSCode "View: Toggle Side Bar Visibility" (Ctrl+B). The sidebar is
				// open whenever an activity-bar view (explorer/search/scm) is active.
				// Closing remembers the last view so reopening restores it; a bare
				// reopen with no memory falls back to Explorer.
				const views = ['explorer', 'search', 'scm'];
				if (views.indexOf(this.activity) !== -1) {
					this._lastActivity = this.activity;
					this.activity = '';
				} else {
					this.activity = this._lastActivity || 'explorer';
				}
			},
			/* Search.vue asks the parent to open its result set in the main editor.
			   One search tab per distinct query: re-opening a query reveals and
			   refreshes the existing tab instead of duplicating it. */
			openSearchEditorFromChild({ query, results, options }) {
				const q = String(query || '').trim();
				if (!q) return;
				const existing = this.searchEditors.find((e) => String(e.query || '').trim() === q);
				if (existing) {
					this.updateSearchEditor(existing.id, { results, options: options || existing.options || {} });
					this.searchEditorActiveId = existing.id;
				} else {
					const id = `se-${++this.searchEditorSeq}`;
					this.searchEditors = [...this.searchEditors, { id, query, options: options || {}, results }];
					this.searchEditorActiveId = id;
				}
				this.trimOpenEditors();
				this.restorePanelForEditor();
			},
			/* Enter in the search editor: adopt the edited query/filters and re-run. */
			onSearchEditorRun({ query, options }) {
				const ed = this.activeSearchEditor;
				if (!ed) return;
				this.updateSearchEditor(ed.id, { query, options: options || {} });
				this.runSearchEditorQuery(ed.id);
			},
			updateSearchEditor(id, patch) {
				this.searchEditors = this.searchEditors.map((e) => (e.id === id ? { ...e, ...patch } : e));
			},
			/* Run (or re-run) one search editor's query with its own options. */
			async runSearchEditorQuery(id = this.searchEditorActiveId) {
				const ed = this.searchEditors.find((e) => e.id === id);
				if (!ed) return;
				const q = String(ed.query || '').trim();
				if (!q) return;
				const o = ed.options || {};
				try {
					const { data } = await axios.get('api/search.json', { params: {
						q,
						case: o.caseSensitive ? 1 : 0,
						word: o.wholeWord ? 1 : 0,
						regex: o.regex ? 1 : 0,
						inc: String(o.include || '').trim(),
						exc: String(o.exclude || '').trim(),
						noIgnore: o.useExcludeSettings === false ? 1 : 0,
					} });
					if (!data || !data.ok) return;
					let files = data.files || [];
					if (o.onlyChangedFiles) {
						const changed = new Set([
							...((this.status && this.status.staged) || []),
							...((this.status && this.status.changes) || []),
						].map((f) => f.path));
						files = files.filter((f) => changed.has(f.path));
					}
					if (o.onlyOpenEditors) {
						const open = new Set(this.searchOpenPaths);
						files = files.filter((f) => open.has(f.path));
					}
					const total = files.reduce((n, f) => n + f.matches.length, 0);
					this.updateSearchEditor(id, {
						results: { ...data, files, total, fileCount: files.length },
					});
				} catch (e) { /* keep whatever is already shown */ }
			},
			/* Open a search hit as a plain editor and reveal the matched line. */
			async openSearchResult(filePath, line) {
				if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
				this.restorePanelForEditor();
				this.searchEditorActiveId = null;
				this.pinnedPath = filePath;
				await this.openPlainTab(filePath);
				this.$nextTick(() => this.revealLineInPlainEditor(line));
			},
			revealLineInPlainEditor(line) {
				if (!line) return;
				const lines = (this.plainText || '').split('\n');
				if (line < 1 || line > lines.length) return;
				let pos = 0;
				for (let i = 0; i < line - 1; i++) pos += lines[i].length + 1;
				this.requestPlainCaret(pos, pos + lines[line - 1].length);
				this.cursorLine = line;
			},
			/* The temporary commit-message editor (path may be prefixed). */
			isCommitMsgPath(p) {
				return typeof p === 'string' && p.includes('COMMIT_EDITMSG');
			},
			/* Message text from the temporary COMMIT_EDITMSG editor: exactly what
			   `git commit` does — drop lines starting with '#' (comments), keep
			   everything else (even a status-looking line whose '#' was removed). */
			commitMessageFromEditorText(text) {
				return String(text || '').split('\n')
					.filter((l) => {
						const t = l.trim();
						return t && !t.startsWith('#');
					})
					.join('\n').trim();
			},
			async closeFile() {
				const sel = this.selected;
				// Remember where the closing tab sits in the Open Editors order, so
				// the tab before it becomes active (VSCode activates the previous
				// editor, not the first one in the list).
				const closingIdx = sel
					? this.editorTabs.findIndex((t) => t.path === sel.path && (t.kind === 'plain') === !!sel.plain)
					: -1;
				// Closing the temporary commit-message editor commits its message
				// (like finishing `git commit`); an empty message aborts.
				let commitFromEditor = false;
				if (sel && this.isCommitMsgPath(sel.path)) {
					let m = this.commitMessageFromEditorText(this.plainText);
					if (!m) {
						// No unsaved text in the active editor: read the saved file.
						try {
							const { data } = await axios.get('api/git/file.json', { params: { path: sel.path } });
							if (data && data.ok) m = this.commitMessageFromEditorText(data.content || '');
						} catch (e) { /* ignore */ }
					}
					if (m) { this.commitMessage = m; commitFromEditor = true; }
					else this.showNotice('Commit aborted — empty message', 'err');
				} else if (this.isDirty && !confirm('You have unsaved changes. Close without saving?')) return;
				if (sel) {
					if (sel.plain) this.plainTabs = this.plainTabs.filter((t) => t.path !== sel.path);
					else if (this.previewTab && this.previewTab.path === sel.path) this.previewTab = null;
				}
				this.cursorOffset = 0;
				this._pendingCursorOffset = null;
				this.selected = null;
				this.diff = null;
				this.diffLoading = false;
				this.edits = {};
				this.expandedFolds = {};
				const next = closingIdx > 0
					? this.editorTabs[Math.min(closingIdx - 1, this.editorTabs.length - 1)]
					: this.editorTabs[0];
				if (next && next.kind === 'search') this.searchEditorActiveId = next.id;
				else if (next && next.kind === 'plain') this.openPlainTab(next.path);
				else if (next) { this.selected = { path: next.path, staged: !!next.staged }; this.loadDiff(); }
				if (commitFromEditor) this.doCommit();
			},
			openFile() {
				const rows = (this.diff && this.diff.rows) || [];
				const text = rows.filter(r => r.right).map(r => r.right.text).join('\n');
				if (!text) return;
				const url = URL.createObjectURL(new Blob([text + '\n'], { type: 'text/plain' }));
				window.open(url, '_blank');
			},
			gotoChange(dir) {
				const rows = (this.diff && this.diff.rows) || [];
				const starts = [];
				for (let k = 0; k < rows.length; k++) {
					if (rows[k].kind !== 'context' && (k === 0 || rows[k - 1].kind === 'context')) starts.push(k);
				}
				if (!starts.length) return;
				let i = this.changeIdx;
				if (i < 0 || i >= starts.length) i = dir > 0 ? -1 : starts.length;
				i += dir > 0 ? 1 : -1;
				if (i < 0) i = 0;
				if (i >= starts.length) i = starts.length - 1;
				this.changeIdx = i;
				this.$nextTick(() => {
					const root = this.$el || document;
					const td = root.querySelector('td.code.new[data-row-idx="' + starts[i] + '"]');
					const pane = td && td.closest('.d2h-pane');
					const tr = td && td.closest('tr');
					if (pane && tr) pane.scrollTop = Math.max(0, tr.offsetTop - pane.clientHeight / 2);
				});
			},
			toggleWhitespace() {
				this.showWhitespace = !this.showWhitespace;
			},
			toggleAllFolds() {
				const folds = (this.viewRows || []).filter(r => r.type === 'fold');
				if (!folds.length) return;
				if (folds.some(f => !f.expanded)) {
					const next = { ...this.expandedFolds };
					folds.forEach(f => { next[f.key] = true; });
					this.expandedFolds = next;
				} else {
					this.expandedFolds = {};
				}
			},
			onKeydown(e) {
				// Bottom panel toggle (VSCode: Ctrl+`); Ctrl+J also accepted.
				// These stay global so they work even while the terminal is focused.
				if ((e.ctrlKey || e.metaKey) && !e.shiftKey && !e.altKey
					&& (e.key === '`' || e.key === '~' || e.key === 'j' || e.key === 'J')) {
					e.preventDefault();
					this.togglePanel();
					return;
				}
				// Side bar visibility toggle (VSCode "View: Toggle Side Bar
				// Visibility", Ctrl+B). Kept global — like Ctrl+`/Ctrl+J above —
				// so it works even while the terminal is focused; preventDefault
				// keeps it out of the shell.
				if ((e.ctrlKey || e.metaKey) && !e.shiftKey && !e.altKey
					&& (e.key === 'b' || e.key === 'B')) {
					e.preventDefault();
					this.toggleSidebar();
					return;
				}
				// Quick open (VSCode: Go to File, Ctrl+P). Intercepting Ctrl+P
				// also suppresses the browser's print dialog.
				if ((e.ctrlKey || e.metaKey) && !e.shiftKey && !e.altKey
					&& (e.key === 'p' || e.key === 'P')) {
					e.preventDefault();
					this.quickOpen = !this.quickOpen;
					return;
				}
				// Toggle Search Details (VSCode: Ctrl+Shift+J). Switches to the
				// Search view if needed, then shows/hides the include/exclude panel.
				if ((e.ctrlKey || e.metaKey) && e.shiftKey && !e.altKey
					&& (e.key === 'j' || e.key === 'J')) {
					e.preventDefault();
					if (this.activity !== 'search') this.setActivity('search');
					this.searchDetailsOpen = !this.searchDetailsOpen;
					return;
				}
				// When the xterm.js terminal owns focus, let every other keystroke
				// reach the shell (Ctrl+C, arrows, Ctrl+S/XOFF, function keys…)
				// instead of hijacking them for editor/view shortcuts.
				const ae = document.activeElement;
				if (ae && typeof ae.closest === 'function' && ae.closest('.xterm-host')) return;
				// Language extensions (e.g. Lean 4's F12 "Go to Definition" on
				// imports). Ctrl+F12 is accepted because browsers reserve F12.
				if (this._extensions && this._extensions.handleKeydown(e, this.extensionContext())) {
					e.preventDefault();
					return;
				}
				if ((e.ctrlKey || e.metaKey) && e.shiftKey) {
					const k = e.key.toLowerCase();
					if (k === 'e') { e.preventDefault(); this.setActivity('explorer'); return; }
					if (k === 'f') { e.preventDefault(); this.setActivity('search'); return; }
					if (k === 'g') { e.preventDefault(); this.setActivity('scm'); return; }
				}
				// Close Editor. Ctrl+W is usually reserved by the browser, so
				// Ctrl+Alt+W is the reliable binding here; Ctrl+F4 also works where
				// the browser doesn't claim it.
				if ((e.ctrlKey || e.metaKey) && !e.shiftKey && (e.key === 'w' || e.key === 'W')) {
					e.preventDefault();
					const seTab = this.editorTabs.find((t) => t.kind === 'search' && t.active);
					if (seTab) this.closeSearchTab(seTab);
					else if (this.selected) this.closeFile();
					return;
				}
				if ((e.ctrlKey || e.metaKey) && e.key === 'F4') {
					e.preventDefault();
					const seTab = this.editorTabs.find((t) => t.kind === 'search' && t.active);
					if (seTab) this.closeSearchTab(seTab);
					else if (this.selected) this.closeFile();
					return;
				}
				if ((e.ctrlKey || e.metaKey) && (e.key === 's' || e.key === 'S')) {
				e.preventDefault();
				this.saveFile();
				return;
			}
			// VSCode "Copy Path of Active File" (Shift+Alt+C) while editing the
			// right (Working Tree) comparison cell or a plain single-file editor:
			// copy the absolute OS path. In the Search sidebar it copies the path
			// of the result row under the pointer (or the active editor if none).
			if (e.altKey && e.shiftKey && (e.key === 'c' || e.key === 'C')) {
				const el = document.activeElement;
				const inDiffCell = el && el.matches && el.matches('td.code.new[contenteditable="true"]');
				const inPlain = !!(el && el.closest && el.closest('.plain-editor'));
				const inSearch = this.activity === 'search';
				const target = (inSearch && this.searchFocusPath)
					|| ((inDiffCell || inPlain || inSearch) && this.selected ? this.selected.path : null);
				if (target) {
					e.preventDefault();
					this.copyPathToClipboard(target);
					return;
				}
			}
			// Ctrl+C with a cross-row selection in the editable diff pane: native
			// copy has nothing selected (each line is its own contenteditable),
			// so copy the tracked row range instead.
			if ((e.ctrlKey || e.metaKey) && !e.shiftKey && !e.altKey && (e.key === 'c' || e.key === 'C') && this.textSel) {
				e.preventDefault();
				this.copySelectedRows();
				return;
			}
			// ArrowUp/ArrowDown inside an editable diff cell: each cell is a
			// single-line contenteditable, so the browser can't move the caret to
			// the row above/below. Move focus to the adjacent editable cell and
			// keep the caret at the same column (VSCode-style vertical movement).
			// Shift extends a painted row-range selection instead.
			const el = document.activeElement;
			if (el && el.matches && el.matches('td.code.new[contenteditable="true"]')) {
				if (e.key === 'Escape' && this.textSel) { e.preventDefault(); this.clearRightSelection(); return; }
				// Ctrl+Home / Ctrl+End: jump to the very start / end of the document.
				// Each row is its own contenteditable, so the browser default only
				// moves inside the current cell; move focus to the first/last cell.
				if ((e.ctrlKey || e.metaKey) && !e.shiftKey && !e.altKey
					&& (e.key === 'Home' || e.key === 'End')) {
					const cells = Array.from(document.querySelectorAll('td.code.new[contenteditable="true"]'));
					if (cells.length) {
						e.preventDefault();
						this.clearRightSelection();
						const toEnd = e.key === 'End';
						const target = toEnd ? cells[cells.length - 1] : cells[0];
						target.focus();
						target.scrollIntoView({ block: 'nearest' });
						requestAnimationFrame(() => {
							this.setCaretOffset(target, toEnd ? target.textContent.length : 0);
						});
						return;
					}
				}
				if (e.key === 'ArrowUp' || e.key === 'ArrowDown') {
					e.preventDefault();
					const dir = e.key === 'ArrowDown' ? 1 : -1;
					if (e.shiftKey) this.extendRightSelection(el, dir);
					else { this.clearRightSelection(); this.moveRowFocus(el, dir); }
					return;
				}
				// ArrowRight at the end / ArrowLeft at the start of a line: each cell
				// is its own contenteditable, so the browser can't cross into the
				// adjacent row. Move the caret to the next/previous line's edge.
				if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
					const off = this.getCaretOffset(el);
					const len = el.textContent.length;
					const atEdge = e.key === 'ArrowRight' ? off >= len : off <= 0;
					if (atEdge) {
						const dir = e.key === 'ArrowRight' ? 1 : -1;
						const edge = e.key === 'ArrowRight' ? 'start' : 'end';
						if (this.moveRowFocusEdge(el, dir, edge)) {
							e.preventDefault();
							this.clearRightSelection();
						}
					}
				}
			}
		},
		/* VSCode "Copy Path of Active File": absolute OS path of the open file. */
		copyPathToClipboard(pathOverride) {
			const rel = pathOverride || (this.selected && this.selected.path);
			if (!rel) return;
			const root = this.status && this.status.root;
			if (!root) return;
			const abs = root.replace(/[\\/]+$/, '') + '/' + rel;
			const done = () => this.showNotice('Copied: ' + abs, 'ok');
			if (navigator.clipboard && navigator.clipboard.writeText) {
				navigator.clipboard.writeText(abs).then(done).catch(() => this.copyTextFallback(abs, done));
			} else {
				this.copyTextFallback(abs, done);
			}
		},
		copyTextFallback(text, done) {
			const ta = document.createElement('textarea');
			ta.value = text;
			ta.setAttribute('readonly', '');
			ta.style.position = 'fixed';
			ta.style.top = '-1000px';
			document.body.appendChild(ta);
			ta.select();
			try { document.execCommand('copy'); done(); } catch (e) { /* ignore */ }
			document.body.removeChild(ta);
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
		/* Horizontal line wrap: move to the neighbouring editable row and put the
		   caret at its start ('start') or end ('end'). Returns false if no row. */
		moveRowFocusEdge(currentEl, dir, edge) {
			const cells = Array.from(document.querySelectorAll('td.code.new[contenteditable="true"]'));
			const idx = cells.indexOf(currentEl);
			if (idx < 0) return false;
			const target = cells[idx + dir];
			if (!target) return false;
			target.focus();
			requestAnimationFrame(() => {
				this.setCaretOffset(target, edge === 'end' ? target.textContent.length : 0);
			});
			return true;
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

	created() {
		// Extension host: language extensions contribute commands + keybindings
		// (see client/extensions/). Registered before mount so the first
		// keydown already dispatches to them.
		this._extensions = new ExtensionHost().register(lean4).register(javascript);
	},

	mounted() {
		this.loadStatus();
		this.loadSettings();
		this.pollTimer = setInterval(() => this.loadStatus(), 5000);
		// Capture phase: CodeMirror's keymap must not consume these chords.
		// Alt+Left/Right preview the previous/next Open Editors entry and
		// override the browser's Back/Forward navigation. Repeated arrows walk
		// the list; releasing Alt activates the highlighted entry.
		this._onEditorSwitchKeydown = (e) => {
			const ctrl = e.ctrlKey || e.metaKey;
			if ((e.key === 'ArrowLeft' || e.key === 'ArrowRight')
				&& e.altKey && !ctrl && !e.shiftKey) {
				e.preventDefault();
				e.stopPropagation();
				this.openEditorSwitch(e.key === 'ArrowLeft');
				return;
			}
			if (e.key === 'Escape' && this.editorSwitch.open) {
				e.preventDefault();
				e.stopPropagation();
				this.cancelEditorSwitch();
			}
		};
		this._onEditorSwitchKeyup = (e) => {
			if (e.key === 'Alt') this.commitEditorSwitch();
		};
		window.addEventListener('keydown', this._onEditorSwitchKeydown, true);
		window.addEventListener('keyup', this._onEditorSwitchKeyup, true);
		window.addEventListener('blur', this.commitEditorSwitch);
		window.addEventListener('keydown', this.onKeydown);
		// Warn before the browser closes the tab (Ctrl+W) with unsaved edits.
		this._beforeUnload = (e) => {
			if (this.isDirty) { e.preventDefault(); e.returnValue = ''; }
		};
		window.addEventListener('beforeunload', this._beforeUnload);
	},

	unmounted() {
		if (this.pollTimer) clearInterval(this.pollTimer);
		clearTimeout(this._editorSwitchCommitTimer);
		if (this.noticeTimer) clearTimeout(this.noticeTimer);
		if (this.settingsTimer) clearTimeout(this.settingsTimer);
		if (this._beforeUnload) window.removeEventListener('beforeunload', this._beforeUnload);
		if (this._onEditorSwitchKeydown) window.removeEventListener('keydown', this._onEditorSwitchKeydown, true);
		if (this._onEditorSwitchKeyup) window.removeEventListener('keyup', this._onEditorSwitchKeyup, true);
		window.removeEventListener('blur', this.commitEditorSwitch);
		window.removeEventListener('keydown', this.onKeydown);
	},
});

const {
	status, selected, diff, diffLoading, stagedOpen, changesOpen,
	commitMessage, notice, expandedFolds, edits, saving,
	viewAsTree, treeOpen, activity, activityItems, showWhitespace, foldsCollapsed,
	blameTooltip, blameText, totalChanges, hasChanges, viewRows, selectedEntry, selectedDeleted,
	canEditRight, isDirty, stagedTreeRows, changesTreeRows,
	baseName, dirName,
	loadStatus, selectFile, setView, openFileForEdit,
	stageFile, unstageFile, stageAll, unstageAll, discardFile, discardAll, stageBlock, revertBlock, leftPanePct, activeBlockGIdx, onRightFocus, onRightBlur,
	generateMessage, doCommit, syncChanges, syncing, toggleFold,
	onRightInput, saveFile, closeFile, openFile, gotoChange, toggleWhitespace, toggleAllFolds, onKeydown,
	pickPathFile,
	isPlainFile, editorTabs, activateTab, closeTab,
	rightSelRange,
	plainText, plainCaret, onPlainInput, onEditorCursor,
	cursorLine, cursorCol, fileLanguage, onRightCursor,
	searchFocusPath, searchDetailsOpen, searchHistory,
	searchSidebarState, statusLoaded, settingsLoaded,
	searchEditors, searchEditorActiveId, activeSearchEditor, searchEditorActive,
	searchOpenPaths, openSearchEditorFromChild,
	openSearchResult, onSearchEditorRun,
	toggleViewAsTree, isFolderOpen, toggleFolder, setActivity, clickActivity,
	missingPaths, newUntitledFile, closeAllEditors,
	openCreatedFile, explorerRefreshKey,
	quickOpen,
	editorSwitch, selectEditorSwitch, cancelEditorSwitch,
	clearRightSelection,
	panelOpen, panelHeight, panelResizing, startPanelResize, sidebarWidth, sidebarResizing, startSidebarResize, panelMaximized, togglePanelMaximized, togglePanel,
} = self.globals;
</script>

<style scoped>
/* Activity-bar glyphs use the official VSCode codicon font (loaded from
   vscode.ejs, where the page <base> makes the font URL resolve correctly). */
.codicon {
  font: normal normal normal 24px/1 codicon;
  display: inline-block;
  text-align: center;
  text-transform: none;
  text-rendering: auto;
  font-synthesis: none;
  -webkit-font-smoothing: antialiased;
}
.codicon-source-control::before { content: "\ea68"; }
.codicon-search::before { content: "\ea6d"; }
.codicon-files::before { content: "\eaf0"; }
.codicon-file::before { content: "\ea7b"; }
.codicon-close-all::before { content: "\eac1"; }
.codicon-save-all::before { content: "\eb49"; }
.codicon-lock::before { content: "\ea75"; }
.codicon-ellipsis::before { content: "\ea7c"; }
/* ---------- welcome / default page moved to Welcome.vue ---------- */

/* ---------- Search editor tab moved to SearchEditor.vue ---------- */
.activity-bar .ab-icon { cursor: pointer; }

.vscode-app {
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
  --bg-statusbar: #181818;
  --text: #cccccc;
  --text-dim: #858585;
  --hover: #2a2d2e;
  --selected: #094771;
  --border: #1e1e1e;
  /* VSCode dark scrollbar slider colors (defaults of --vscode-scrollbarSlider.*) */
  --sb-thumb: rgba(121, 121, 121, 0.4);
  --sb-thumb-hover: rgba(100, 100, 100, 0.7);
  --sb-thumb-active: rgba(191, 191, 191, 0.4);
}
.vscode-body { display: flex; flex: 1; min-height: 0; }

/* ---------- VSCode-style borderless scrollbars ----------
   Every scroll container on the page shares ONE style, matching real VSCode
   (workbench.desktop.main.css): a transparent track and a slider painted with
   background-clip:padding-box over a 4px transparent border, so it floats
   inset and never touches the edge (borderless), with no arrow buttons at
   either end. Colors are the dark defaults of --vscode-scrollbarSlider.*
   (see --sb-* vars above). :deep() is used because some descendants (xterm.js)
   are created at runtime and carry no scoped-style attribute. */
/* Firefox only: setting scrollbar-width/color in Chrome makes it ignore all
   ::-webkit-scrollbar-* rules and fall back to the OS scrollbar with arrow
   buttons. Keep the standard properties for Firefox, webkit rules for Chrome. */
@supports (-moz-appearance: none) {
  :deep(*) {
    scrollbar-width: thin;
    scrollbar-color: var(--sb-thumb) transparent;
  }
}
:deep(*)::-webkit-scrollbar { width: 14px; height: 14px; }
:deep(*)::-webkit-scrollbar-track { background: transparent; }
:deep(*)::-webkit-scrollbar-thumb {
  background: var(--sb-thumb);
  background-clip: padding-box;
  border: 4px solid transparent;
  border-radius: 8px;
}
:deep(*)::-webkit-scrollbar-thumb:hover,
:deep(*)::-webkit-scrollbar-thumb:active { background: var(--sb-thumb-hover); background-clip: padding-box; }
:deep(*)::-webkit-scrollbar-corner { background: transparent; }
:deep(*)::-webkit-scrollbar-button { display: none; width: 0; height: 0; }

/* ---------- activity bar ---------- */
.activity-bar {
  width: 40px;
  flex-shrink: 0;
  background: var(--bg-activity);
  display: flex;
  flex-direction: column;
  align-items: center;
  padding-top: 8px;
}
.ab-icon {
  width: 40px;
  height: 40px;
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
/* While syncing, the SCM count badge turns into a small spinning circle (VSCode). */
.ab-icon .ab-badge.ab-badge-spin {
  border-radius: 50%;
  width: 16px;
  min-width: 16px;
  padding: 0;
  display: inline-flex;
  align-items: center;
  justify-content: center;
}
.ab-icon .ab-badge .ab-spinner {
  width: 10px;
  height: 10px;
  box-sizing: border-box;
  border-radius: 50%;
  border: 2px solid rgba(255, 255, 255, 0.35);
  border-top-color: #ffffff;
  animation: ab-badge-spin 0.8s linear infinite;
}
@keyframes ab-badge-spin { to { transform: rotate(360deg); } }

/* ---------- sidebar ---------- */
.sidebar {
  width: 320px;
  flex-shrink: 0;
  background: var(--bg-sidebar);
  display: flex;
  flex-direction: column;
  overflow: hidden;
}
/* VSCode grid sash between sidebar and editor: 4px hit area, transparent at
   rest and painted #007FD4 (focusBorder) on hover/drag. */
.sidebar-sash {
  flex-shrink: 0;
  width: 4px;  box-sizing: border-box;
  position: relative;
  cursor: ew-resize;
  background: var(--bg-sidebar);
  border-left: 1px solid #1e1e1e;
}
.sidebar-sash::before {
  content: "";
  position: absolute;
  top: 0;
  left: 0;
  width: 100%;
  height: 100%;
  border-radius: 2px;
  background: transparent;
  transition: background-color .1s ease-out;
}
.sidebar-sash:hover::before,
.sidebar-sash.active::before { background: #007FD4; }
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

.notice { font-size: 12px; padding: 3px 6px; border-radius: 2px; }
.notice.ok { background: rgba(155,185,85,0.15); color: #81b88b; }
.notice.err { background: rgba(239,68,68,0.15); color: #f48771; }
/* Global toast: bottom-right, above every view (copy path, save, … feedback). */
.global-notice {
  position: fixed; right: 16px; bottom: 30px; z-index: 3200;
  padding: 7px 12px; border: 1px solid #454545; border-radius: 3px;
  background: #252526; box-shadow: 0 2px 10px rgba(0, 0, 0, 0.5);
  font-size: 12px;
}
.global-notice.ok { background: #252526; color: #89d185; border-color: #454545; }
.global-notice.err { background: #252526; color: #f48771; border-color: #454545; }
.fade-enter-active, .fade-leave-active { transition: opacity .2s; }
.fade-enter-from, .fade-leave-to { opacity: 0; }

/* groups */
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
.file-name {
  flex: 1;
  min-width: 0;
  overflow: hidden;
  text-overflow: ellipsis;
  white-space: nowrap;
}
.file-name .basename { color: #cccccc; }
.file-name.deleted, .file-name.deleted .basename, .file-name.deleted .dirname {
  text-decoration: line-through;
  text-decoration-color: #f48771;
}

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

/* ---------- main / diff editor ---------- */
.main { flex: 1; min-width: 0; background: var(--bg-main); display: flex; flex-direction: column; overflow: hidden; }
/* Contains the file tab, breadcrumb and editor content; hidden as a unit when
   the bottom panel is maximized so the panel can fill the whole main area. */
.editor-group { flex: 1; min-height: 0; display: flex; flex-direction: column; }
.empty-big { font-size: 56px; color: #3c3c3c; margin-bottom: 12px; }

.diff-tabs {
  display: flex;
  align-items: center;
  background: #252526;
  border-bottom: 1px solid #1e1e1e;
  height: 35px;
  flex-shrink: 0;
  min-width: 0;
  overflow: hidden;
}
/* Editor tab strip moved to OpenEditorTabs.vue */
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

/* ---------- status bar moved to StatusBar.vue ---------- */

/* ---------- bottom panel: integrated terminal ---------- */
/* VSCode grid sash: 4px hit area between the editor and panel, transparent at
   rest and painted with the focusBorder color (#007FD4) on hover/drag. */
.panel-sash {
  flex-shrink: 0;
  height: 4px;
  box-sizing: border-box;
  position: relative;
  cursor: ns-resize;
  background: #181818;
  border-top: 1px solid #2b2b2b;
}
.panel-sash::before {
  content: "";
  position: absolute;
  left: 0;
  right: 0;
  top: 0;
  height: 100%;
  border-radius: 2px;
  background: transparent;
  transition: background-color .1s ease-out;
}
.panel-sash:hover::before,
.panel-sash.active::before { background: #007FD4; }
/* Maximized panel: hide the entire editor group (file tab, breadcrumb,
   content) so the panel fills the main area — matches real VSCode. */
.main.panel-maximized .editor-group { display: none; }

/* Ctrl+P quick open moved to QuickOpen.vue */
</style>
