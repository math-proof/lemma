<template>
  <div class="vscode-app">
    <div class="vscode-body">
      <!-- VSCode activity bar (entries contributed by the view SFCs) -->
      <ActivityBar :ref="$refs.ActivityBar" />

      <!-- Source Control sidebar (SCM view) -->
      <SourceControl
        v-show="currentActivity === 'scm'"
        :ref="$refs.SourceControl"
        @open-file="openFileForEdit"
        @stage="stageFile"
        @unstage="unstageFile"
        @stage-all="stageAll"
        @unstage-all="unstageAll"
        @discard="discardFile"
        @discard-all="discardAll"
        @commit="doCommit"
        @refresh="loadStatus"
        @after-mutation="afterMutation"
        @notice="showNotice"
      />

      <!-- Explorer placeholder sidebar -->
      <!-- Explorer sidebar (VSCode file tree) -->
      <Explorer
        v-if="currentActivity === 'explorer'"
        :ref="$refs.Explorer"
        :status="currentStatus"
        :editor-tabs="editorTabs"
        :missing-paths="missingPaths"
        :refresh-key="explorerRefreshKey"
        :search-editor-active="searchEditorActive"
        :open-editors-open="openEditorsOpen"
        @toggle-open-editors="openEditorsOpen = $event"
        @open-file="openFileForEdit"
        @preview-file="previewExplorerFile"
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
        v-else-if="currentActivity === 'search' && settingsLoaded"
        :status="currentStatus"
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
      <div class="sidebar-sash" v-if="currentActivity === 'explorer' || currentActivity === 'search' || currentActivity === 'scm'" :class="{ active: sidebarResizing }" @mousedown="startSidebarResize"></div>

      <!-- editor / diff area -->
      <main class="main" :class="{ 'panel-maximized': panelOpen && panelMaximized }">
        <!-- Editor group: file tab + breadcrumb + content. Hidden as a whole
             when the bottom panel is maximized (VSCode hides the entire editor
             so the panel fills the area), and fully restored on unmaximize. -->
        <div class="editor-group">
        <!-- No editor at all: welcome page (a search editor is a tab too).
             Pinned/preview tabs count even if their active selection was lost
             (e.g. a closed diff after its git change disappeared). -->
        <Welcome v-if="!selected && !editorTabs?.length" />
        <template v-else>
          <div class="diff-tabs">
            <OpenEditorTabs :tabs="editorTabs"
                            :is-dirty="isDirty"
                            :selected-deleted="selectedDeleted"
                            :missing-paths="missingPaths"
                            :status="currentStatus"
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
                         :ref="$refs.GitDiffEditor"
                         :rows="viewRows"
                         :edits="edits"
                         :sel-range="rightSelRange"
                         :left-pane-pct="leftPanePct"
                         :can-edit-right="canEditRight"
                         :selected-path="selected.path"
                         :selected-deleted="selectedDeleted"
                         :missing-paths="missingPaths"
                         :loading="diffLoading"
                         :binary="!!(diff && diff.binary)"
                         :staged="!!selected.staged"
                         @fold-toggle="toggleFold"
                         @edit="onRightInput"
                         @cursor="onRightCursor"
                         @clear-selection="clearRightSelection"
                         @stage-block="stageBlock"
                         @revert-block="revertBlock"
                         @resize="leftPanePct = $event"
                         @pick-file="pickPathFile" />
          </template>
          <Welcome v-else />
        </template>
        </div>

        <!-- Bottom panel: integrated terminal (Ctrl+J / Ctrl+`) -->
        <div v-if="panelOpen" class="panel-sash" :class="{ active: panelResizing }" @mousedown="startPanelResize"></div>
        <TerminalPanel
          v-if="panelOpen"
          :height="panelHeight"
          :maximized="panelMaximized"
          @close="togglePanel()"
          @toggle-maximize="togglePanelMaximized()"
          @open-file-at="openTerminalFileAt"
          @focus-folder="focusTerminalFolder" />
      </main>
    </div>

    <!-- VSCode status bar -->
    <StatusBar :status="currentStatus" :has-changes="hasChanges"
               :cursor-line="cursorLine" :cursor-col="cursorCol"
               :blame-request="blameRequest" :notice="notice"
               :file-language="fileLanguage"
               @clear-notice="notice = null" />

    <!-- Ctrl+P quick open (VSCode quick pick) -->
    <QuickOpen v-if="quickOpen" @close="quickOpen = false" @open-file="openFileForEdit" />

    <!-- Alt+Arrow held editor switcher (release Alt to commit) -->
    <EditorSwitcher v-if="editorSwitch.open"
                    :tabs="editorTabs"
                    :index="editorSwitch.index"
                    @hover="editorSwitch.index = $event"
                    @select="selectEditorSwitch"
                    @close="cancelEditorSwitch" />

  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import axios from "axios";
// Bottom panel (xterm.js PTY terminal) lives in its own SFC.
import TerminalPanel from "./TerminalPanel.vue";
// Source Control sidebar lives in its own SFC.
import SourceControl from "./SourceControl.vue";
// Search sidebar lives in its own SFC.
import Search from "./Search.vue";
// Explorer sidebar lives in its own SFC.
import Explorer from "./Explorer.vue";
// VSCode activity bar (icon strip) lives in its own SFC.
import ActivityBar from "./ActivityBar.vue";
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
import {
  baseName,
  tabActive as sharedTabActive,
  previewTabModel,
  previewTabSetting,
  pinPreviewTab,
} from "../js/editorTabs.js";
import { isDiffDirty, serializeDiffDraft, applyBlockRevert, deleteDiffRows } from "../js/diffDraft.js";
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

/* Fallback used before SourceControl (which owns `status`) has mounted. */
const EMPTY_STATUS = { ok: false, root: '', branch: '', upstream: '', staged: [], changes: [], untracked: [], ahead: 0, behind: 0 };

/* Rebuild the old side of a single-file unified diff. Parsed from the raw diff
   because the server's row parser treats any line starting with `--- ` as a
   file header — but a deleted Lean comment line (`-- foo` → `--- foo`) starts
   the same way and would be silently dropped. */
function oldTextFromUnifiedDiff(raw) {
	const out = [];
	let inHeader = false;
	for (const line of String(raw || '').split('\n')) {
		if (line.startsWith('diff --git ')) { inHeader = true; continue; }
		if (line.startsWith('@@')) { inHeader = false; continue; }
		if (inHeader) continue; // diff/index/---/+++/mode headers
		if (line.startsWith('\\')) continue; // "\ No newline at end of file"
		if (line.startsWith('+')) continue;
		if (line.startsWith('-') || line.startsWith(' ')) out.push(line.slice(1));
	}
	return out.length ? out.join('\n') + '\n' : '';
}

const self = new Vue({
	$refs: {
		GitDiffEditor: null,
		ActivityBar: null,
		SourceControl: null,
		Explorer: null,
	},

	data() {
		return {
			// Maximum entries in Open Editors (preview + pinned + search tabs).
			openEditorsLimit: 20,
			statusLoaded: false,
			selected: null,     // { path, staged }
			diff: null,
			diffLoading: false,
			openEditorsOpen: false, // Explorer "Open Editors" section (VSCode defaults collapsed)
			// Ctrl+P quick open (state/logic live in QuickOpen.vue)
			quickOpen: false,
			// Alt+Arrow switcher: open while Alt is held.
			editorSwitch: { open: false, index: 0, openedAt: 0 },
			notice: null,       // { text, type: 'ok'|'err' }
			expandedFolds: {},  // fold-key -> true for unfolded unchanged regions
			edits: {},          // diff.rows index -> edited text (right pane, unsaved)
			saving: false,
				showWhitespace: false,
				changeIdx: -1,
				leftPanePct: 50,   // left pane width share, changed by dragging the splitter
					plainText: '',         // single-editor content (file with no git changes)
				plainCaret: null,      // { offset, end, nonce } request for CodeEditor.vue
				cursorSelectionEnd: 0,
				plainOriginal: '',     // content as loaded/saved (dirty check)
				cursorOffset: 0,       // caret offset in the plain editor (persisted)
				cursorLine: 1,         // status bar Ln/Col of the focused editor
				cursorCol: 1,
				blameRequest: 0,        // incremented on each diff load; StatusBar owns blame data/fetching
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
				settingsDirty: false,   // a debounced save is pending (flushed on pagehide)
				settingsBaseline: null, // snapshot last persisted; saves send only deltas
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
				// Queries executed in the editor find/replace panel (CodeMirror).
				findHistory: [],
		};
	},

	computed: {
		/* ActivityBar owns the live view id (its `activity` data). We read it
		   through the runtime's synthesize: `$refs.ActivityBar` is a ref whose
		   .value is the child's expose proxy (proxyRefs), so this stays reactive.
		   Falls back to 'scm' before the child has mounted (first paint). */
		currentActivity() {
			return this.ActivityBar?.activity ?? 'scm';
		},
		/* SourceControl owns `status`; the parent reads it through $refs.
		   Falls back to an empty shape before the child mounts. */
		currentStatus() {
			return this.SourceControl?.status ?? EMPTY_STATUS;
		},
		/* hasChanges is computed in SourceControl (which owns status); we only
		   reference it through $refs. Default false before mount. */
		hasChanges() {
			return this.SourceControl?.hasChanges ?? false;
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
			const list = this.selected.staged ? this.currentStatus.staged : this.currentStatus.changes;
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
			const preview = previewTabModel(this.previewTab);
			if (preview) tabs.push(preview);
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
			// While a save is in flight, treat the buffer as clean so any async
			// post-save work (SCM status refresh, diff re-fetch) can't trigger a
			// spurious "You have unsaved changes — discard?" confirm. The edits
			// are cleared atomically with the fresh diff in refreshDiffSilent.
			if (this.saving) return false;
			if (this.isPlainFile) return this.plainText !== this.plainOriginal;
			return isDiffDirty(this.diff && this.diff.rows, this.edits);
		},
		/* UI state persisted to .vscode/frontend.json (gitignored). */
		persistentSettings() {
			return {
				activity: this.currentActivity,
				panelOpen: this.panelOpen,
				panelHeight: this.panelHeight,
				panelMaximized: this.panelMaximized,
				sidebarWidth: this.sidebarWidth,
				viewAsTree: this.SourceControl?.viewAsTree ?? false,
				showWhitespace: this.showWhitespace,
				foldsCollapsed: this.foldsCollapsed,
				stagedOpen: this.SourceControl?.stagedOpen ?? true,
				changesOpen: this.SourceControl?.changesOpen ?? true,
				openEditorsOpen: this.openEditorsOpen,
				leftPanePct: this.leftPanePct,
				searchHistory: this.searchHistory,
				findHistory: this.findHistory,
				previewFile: previewTabSetting(this.previewTab),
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
				const { patch, snapshot } = this.settingsPatch();
				if (!Object.keys(patch).length) { this.settingsDirty = false; return; }
				this.settingsDirty = true;
				clearTimeout(this.settingsTimer);
				this.settingsTimer = setTimeout(() => {
					this.settingsDirty = false;
					axios.post('api/settings', patch)
						.then(() => { this.settingsBaseline = snapshot; })
						.catch(() => {});
				}, 400);
			},
		},
	},

	methods: {
		/* ---- helpers ---- */
		showNotice(text, type = 'ok') {
			this.notice = { text, type };
		},

		/* ---- data loading ---- */
		/* SourceControl owns the status fetch + polling (it is always mounted).
		   This delegator keeps existing callers — save/stage/commit/refresh —
		   working unchanged. */
		async loadStatus() {
			await this.SourceControl?.loadStatus?.();
		},
		/* Called by SourceControl after each successful fetch. The parent keeps
		   only the editor-side reconciliation (selection/preview), since that
		   touches tabs and the diff view it owns. */
		reconcileStatus(data) {
			this.statusLoaded = true;
			const sel = this.selected;
			// A suggestion only applies while its source file remains active.
			if (this._pendingStageNav && (!sel || sel.path !== this._pendingStageNav.from)) {
				this._pendingStageNav = null;
			}
			const preferredPath = this._pendingStageNav && this._pendingStageNav.nextPath;
			const stillThere = sel && (
				(sel.staged && data.staged.some((f) => f.path === sel.path)) ||
				(!sel.staged && data.changes.some((f) => f.path === sel.path))
			);
			// A file picked from the breadcrumb may have no pending changes; keep it.
			// Exception: the user just staged that very file — notably a deletion,
			// which opens in a pinned plain editor — so advance to the next change.
			// On first load (no selection yet) stay on the empty welcome page —
			// don't auto-open a comparative view.
			const justStaged = !!(this._pendingStageNav && sel && this._pendingStageNav.from === sel.path);
			if (sel && !stillThere && (justStaged || sel.path !== this.pinnedPath)) {
				const preferred = preferredPath
					? data.changes.find((f) => f.path === preferredPath)
					: null;
				// If the expected successor is no longer in the list, keep the
				// position: take the change that now sorts right after it.
				const anchor = preferredPath || sel.path;
				const nearest = preferred ? null : nextChangeByPathOrder(data.changes, anchor);
				this._pendingStageNav = null;
				// Entries in `data.changes` are the working-tree side. Their `staged`
				// flag is about the index column (an `MD` file has staged=true), so it
				// must NOT be forwarded — selecting the change view has to stay
				// unstaged, otherwise a worktree deletion opens as a staged diff.
				const nextChange = preferred || nearest;
				if (nextChange) this.selectFile(nextChange, false);
				else if (data.staged[0]) this.selectFile(data.staged[0], true);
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
			this.refreshMissingPaths();
		},

		async loadDiff() {
			if (!this.selected) { this.diff = null; this.edits = {}; return; }
			this.diffLoading = true;
			this.expandedFolds = {};
			this.edits = {}; // discard unsaved in-DOM edits; fresh diff from disk
			this.cursorLine = 1;
			this.cursorCol = 1;
			this.plainCaret = null;
			this.blameRequest += 1;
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
					let text = null;
					if (this.selectedDeleted) {
						// VSCode shows a normal editor for a deletion (no diff). The
						// pre-deletion text is the old side of the deletion diff.
						const { data } = await axios.get('api/git/diff.json', {
							params: { path: this.selected.path, staged: this.selected.staged ? 1 : 0 },
						});
						text = oldTextFromUnifiedDiff(data && data.raw);
					} else {
						const { data } = await axios.get('api/git/file.json', { params: { path: this.selected.path } });
						if (data && data.ok) {
							if (this.missingPaths[this.selected.path]) {
								const m = { ...this.missingPaths };
								delete m[this.selected.path];
								this.missingPaths = m;
							}
							text = data.content;
						}
					}
					if (text != null) {
						this.plainText = text;
						this.plainOriginal = text;
					}
					// Restore the saved caret position once the editor has the text.
					if (this._pendingDiffCursor) {
						const { line, col } = this._pendingDiffCursor;
						this._pendingDiffCursor = null;
						this._pendingCursorOffset = null;
						const off = this.offsetAtLineCol(this.plainText, line, col);
						this.cursorLine = Math.max(1, Number(line) || 1);
						this.cursorCol = Math.max(1, Number(col) || 1);
						this.requestPlainCaret(off);
					} else if (this._pendingCursorOffset != null) {
						const off = this._pendingCursorOffset;
						this._pendingCursorOffset = null;
						this.requestPlainCaret(off);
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

		/* Opening an SCM entry is implemented by SourceControl (it owns the click);
		   this delegator keeps programmatic callers — status reconciliation,
		   keyboard flows — working unchanged. */
		selectFile(f, staged) {
			return (this.SourceControl?.selectFile ?? (() => null))(f, staged);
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
			// A deletion has nothing to diff against; show its last committed text.
			if (f.x === 'D' || f.y === 'D') { this.openDeletedFile(f, !!f.staged); return; }
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.restorePanelForEditor();
			// If this is the file currently focused in the working-tree diff,
			// carry its caret line/col into the plain editor (otherwise it opens
			// at line 1). Staged diffs use index line numbers, so don't carry
			// those into the working-tree buffer.
			const fromDiff = this.selected && !this.selected.plain && !this.selected.staged
				&& this.selected.path === f.path
				? { line: this.cursorLine, col: this.cursorCol }
				: null;
			this.openPlainTab(f.path, 0, fromDiff);
		},
		/* Open a terminal diagnostic link (`path:line:col`) in the plain editor. */
		openTerminalFileAt({ path, line, col } = {}) {
			if (!path) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.restorePanelForEditor();
			// `diffCursor` is the existing line/col request consumed by loadDiff()
			// once the file text arrives; offsetAtLineCol clamps to line length.
			this.openPlainTab(path, 0, { line: line || 1, col: col || 1 });
		},
		/* Terminal link to a folder: focus it in the Explorer sidebar. */
		focusTerminalFolder({ path } = {}) {
			if (!path) return;
			this.setActivity('explorer');
			// Explorer is v-if, so the ref appears after the flush that mounts it.
			this.$nextTick(() => this.$refs?.Explorer?.value?.revealPath?.(path));
		},
		/* Deleted file: plain editor with the last committed content. The text is
		   rebuilt in loadDiff() from the deletion diff (no worktree file to read). */
		openDeletedFile(f, staged) {
			if (!f) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.stashUntitled();
			this.restorePanelForEditor();
			this.searchEditorActiveId = null;
			this.diff = null;
			this.edits = {};
			this.previewTab = null; // no diff preview for a deletion
			if (!this.plainTabs.some((t) => t.path === f.path)) this.plainTabs.push({ path: f.path });
			this.pinnedPath = f.path;
			this.cursorOffset = 0;
			this._pendingCursorOffset = 0;
			this._pendingDiffCursor = null;
			this.selected = { path: f.path, staged: !!staged, plain: true };
			this.trimOpenEditors();
			return this.loadDiff();
		},
		/* Single-click in Explorer: render the file but keep focus in the tree. */
		previewExplorerFile(f) {
			if (!f || !f.path) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.restorePanelForEditor();
			this.openPlainTab(f.path, 0, null, false);
		},
		/* Open (or focus) a pinned, non-italic tab for a plain editable file. */
		openPlainTab(path, cursorOffset = 0, diffCursor = null, focusEditor = true) {			if (!path) return;
			this.stashUntitled();
			// Any file editor wins over the search editor that may be showing.
			this.searchEditorActiveId = null;
			if (this.isUntitledPath(path)) { this.activateUntitled(path); return; }
			if (!this.plainTabs.some((t) => t.path === path)) this.plainTabs.push({ path });
			this.pinnedPath = path;
			this.cursorOffset = 0;
			// A preview (single click) must not send a caret request: that is what
			// focuses CodeMirror and moves the keyboard caret out of the Explorer.
			this._pendingCursorOffset = focusEditor ? cursorOffset : null;
			this._pendingDiffCursor = focusEditor ? diffCursor : null;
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
				this.showNotice(`Saved ${baseName(p)}`, 'ok');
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
			const inStaged = this.currentStatus.staged.some((f) => f.path === p);
			const entry = [...this.currentStatus.changes, ...this.currentStatus.staged].find((f) => f.path === p);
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
		/* Only the keys that changed since the last save are POSTed. A second
		   page (or a restored older session) therefore cannot overwrite unrelated
		   settings — notably searchHistory — with its own stale copy. */
		settingsPatch() {
			const snapshot = JSON.parse(JSON.stringify(this.persistentSettings));
			const base = this.settingsBaseline || {};
			const patch = {};
			for (const k of Object.keys(snapshot)) {
				if (JSON.stringify(snapshot[k]) !== JSON.stringify(base[k])) patch[k] = snapshot[k];
			}
			return { patch, snapshot };
		},

		/* A reload/close can beat the 400 ms save debounce (a search then a quick
		   reload would lose the new history entry), so flush a pending save while
		   the page is going away. sendBeacon keeps the request alive during unload. */
		flushSettings() {
			if (!this.settingsLoaded || !this.settingsDirty) return;
			clearTimeout(this.settingsTimer);
			this.settingsDirty = false;
			try {
				const { patch, snapshot } = this.settingsPatch();
				if (!Object.keys(patch).length) return;
				this.settingsBaseline = snapshot;
				const body = JSON.stringify(patch);
				if (navigator.sendBeacon) {
					navigator.sendBeacon('api/settings', new Blob([body], { type: 'application/json' }));
				} else {
					fetch('api/settings', {
						method: 'POST',
						headers: { 'Content-Type': 'application/json' },
						body,
						keepalive: true,
					}).catch(() => {});
				}
			} catch { /* non-fatal: the next save will retry */ }
		},

		async loadSettings() {
			const keys = ['activity', 'panelOpen', 'panelHeight', 'panelMaximized', 'sidebarWidth', 'viewAsTree', 'showWhitespace', 'foldsCollapsed', 'stagedOpen', 'changesOpen', 'openEditorsOpen', 'leftPanePct', 'searchHistory', 'findHistory', 'searchDetailsOpen'];
			try {
				const { data } = await axios.get('api/settings.json');
				const s = (data && data.settings) || {};
				for (const k of keys) {
					if (k === 'activity') {
						// ActivityBar owns this field; push the restored value into it.
						if (s.activity !== undefined && this.$mounted?.ActivityBar) this.ActivityBar.activity = s.activity;
						continue;
					}
					if (k === 'viewAsTree') {
						// SourceControl owns the SCM flat/tree preference.
						if (s.viewAsTree !== undefined && this.$mounted?.SourceControl) this.SourceControl.viewAsTree = !!s.viewAsTree;
						continue;
					}
					if (k === 'stagedOpen' || k === 'changesOpen') {
						// SourceControl owns the two SCM group collapse states.
						if (s[k] !== undefined && this.$mounted?.SourceControl) this.SourceControl[k] = !!s[k];
						continue;
					}
					if (s[k] !== undefined) this[k] = s[k];
				}
				this.searchSidebarState = s.searchSidebar && typeof s.searchSidebar === 'object'
					? s.searchSidebar : null;
				// Restore the editor tabs: one italic preview (diff) plus pinned files.
				const pf = s.previewFile;
				this.previewTab = previewTabSetting(pf);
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
			this.settingsBaseline = JSON.parse(JSON.stringify(this.persistentSettings));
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

		stageFile(f, next) {
			const advance = !f.directory && this.selected && !this.selected.staged
				&& this.selected.path === f.path;
			const successor = next || nextChangeFile(this.currentStatus.changes, f.path);
			this._pendingStageNav = advance
				? { from: f.path, nextPath: successor ? successor.path : null }
				: null;
			this.runAction(this.post('stage', { path: f.path }), 'stage');
		},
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

		stageBlock() { const f = this.selectedEntry; if (f) this.stageFile(f); },

		/* Commit message lives in SourceControl (it owns the SCM input). */
		setCommitMessage(text) {
			if (this.SourceControl) this.SourceControl.commitMessage = String(text || '');
		},

		async doCommit(mode = 'commit') {
			const msg = String(this.SourceControl?.commitMessage || '').trim();
			if (!msg) {
				// Like `git commit` / VSCode: open a temporary COMMIT_EDITMSG editor.
				try {
					const { data } = await axios.get('api/git/commit-msg.json');
					if (data && data.ok) {
						this.openFileForEdit({ path: data.path });
						return;
					}
				} catch { /* fall through for commit-message failures */ }
				this.showNotice('Please enter a commit message', 'err');
				return;
			}
			try {
				if (mode !== 'amend' && !this.currentStatus.staged.length) {
					const s = await this.post('stage', { all: true });
					if (!s.ok) { this.showNotice(s.error || 'stage failed', 'err'); return; }
				}
				const data = await this.post('commit', { message: msg, amend: mode === 'amend' });
				if (!data.ok) { this.showNotice(data.error || 'commit failed', 'err'); await this.afterMutation(); return; }
				this.setCommitMessage('');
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
			this.previewTab = pinPreviewTab(this.previewTab, this.selected);
			this.edits[item.gIdx] = e.target.innerText;
		},
		revertBlock(range) {
			if (!this.selected || this.selected.staged) return;
			const next = applyBlockRevert(this.diff && this.diff.rows, this.edits, range);
			if (!next) return;
			this.previewTab = pinPreviewTab(this.previewTab, this.selected);
			this.edits = next;
			this.showNotice('Block reverted in editor — save to write it to disk.', 'ok');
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
		deleteSelectedRows() {
			const range = this.selectionRange();
			if (!range) return false;
			const next = deleteDiffRows(this.diff && this.diff.rows, this.edits, range);
			if (!next) return false;
			this.previewTab = pinPreviewTab(this.previewTab, this.selected);
			// Move focus out of the selected cells first: GitDiffEditor skips the
			// active cell when repainting edits so ordinary typing keeps its caret.
			const cells = Array.from(this.$el.querySelectorAll('td.code.new[contenteditable="true"]'));
			const target = cells.find((td) => Number(td.dataset.rowIdx) > range.hi)
				|| cells.reverse().find((td) => Number(td.dataset.rowIdx) < range.lo);
			if (target) {
				target.focus();
				this.setCaretOffset(target, 0);
			} else if (document.activeElement && document.activeElement.blur) {
				document.activeElement.blur();
			}
			this.edits = next;
			this.clearRightSelection();
			return true;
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
		/* Whether row gIdx contributes a line to the serialized working-tree file
		   (has a right side that wasn't removed in the current draft). */
		rowContributes(gIdx) {
			const rows = this.diff && this.diff.rows;
			if (!rows || !rows[gIdx]) return false;
			if (Object.prototype.hasOwnProperty.call(this.edits, gIdx)) return this.edits[gIdx] != null;
			return !!rows[gIdx].right;
		},
		/* Index of the next (dir=1) or previous (dir=-1) file line on the right
		   side, relative to gIdx — skipping rows removed in the draft and rows
		   with no right side (pure deletions). */
		adjacentRightRow(gIdx, dir) {
			const rows = this.diff && this.diff.rows;
			if (!rows) return -1;
			for (let i = gIdx + dir; i >= 0 && i < rows.length; i += dir) {
				if (this.rowContributes(i)) return i;
			}
			return -1;
		},
		/* Delete at the end of a line: merge it with the next line (VSCode). The
		   merged text lands on this row; the next row is cleared in the draft
		   (omitted on save). The caret stays at the join point. */
		joinLineForward(el) {
			const gIdx = Number(el.dataset.rowIdx);
			if (!Number.isInteger(gIdx)) return false;
			const next = this.adjacentRightRow(gIdx, 1);
			if (next < 0) return false;
			const curText = el.innerText;
			const merged = curText + (this.rowRightText(next) || '');
			this.edits = { ...this.edits, [gIdx]: merged, [next]: null };
			// Paint + place the caret only after Vue and reapplyEdits() settle
			// (rAF), so we never mutate a contenteditable mid-reconcile — the
			// rows may carry intra-line diff <span>s Vue still references.
			requestAnimationFrame(() => {
				el.innerText = merged;
				this.setCaretOffset(el, curText.length);
			});
			return true;
		},
		/* Backspace at the start of a line: merge it into the previous line
		   (VSCode). Focus moves to the previous line; the caret sits at the join. */
		joinLineBackward(el) {
			const gIdx = Number(el.dataset.rowIdx);
			if (!Number.isInteger(gIdx)) return false;
			const prev = this.adjacentRightRow(gIdx, -1);
			if (prev < 0) return false;
			const curText = el.innerText;
			const prevText = this.rowRightText(prev) || '';
			const merged = prevText + curText;
			this.edits = { ...this.edits, [prev]: merged, [gIdx]: null };
			// Move focus, paint and place the caret after Vue settles (rAF) —
			// see joinLineForward for why DOM writes are deferred.
			requestAnimationFrame(() => {
				const cells = Array.from(this.$el.querySelectorAll('td.code.new[contenteditable="true"]'));
				const target = cells.find((td) => Number(td.dataset.rowIdx) === prev);
				if (target) {
					target.focus();
					target.innerText = merged;
					this.setCaretOffset(target, prevText.length);
				}
			});
			return true;
		},
		async saveFile() {
			if (this.saving) return;
			// A save attempt supersedes earlier hints such as "reverted — save…".
			this.notice = null;
			if (this.selected && this.selected.untitled) { await this.saveUntitled(); return; }
			if (!this.isDirty) return;
			this.saving = true;
			// Preserve caret/selection across the save (the content stays put).
			const selStart = this.cursorOffset || 0;
			const selEnd = this.cursorSelectionEnd || selStart;
			try {
				let content;
				if (this.isPlainFile) {
					content = this.plainText;
				} else {
					content = serializeDiffDraft(this.diff && this.diff.rows, this.edits);
				}
				const data = await this.post('write', { path: this.selected.path, content });
				if (!data.ok) { this.showNotice(data.error || 'save failed', 'err'); return; }
				if (this.isPlainFile) this.plainOriginal = this.plainText;
				// Saving the temporary commit-message file feeds the SCM input.
				if (this.isCommitMsgPath(this.selected.path)) {
					const m = this.commitMessageFromEditorText(this.plainText);
					if (m) {
						this.setCommitMessage(m);
						this.showNotice('Commit message ready — click ✓ Commit.', 'ok');
					}
				}
				this.showNotice(`Saved ${baseName(this.selected.path)}`, 'ok');
				if (this.isPlainFile) {
					// Refresh SCM state only — don't reload the editor content.
					this.edits = {};
					await this.loadStatus();
					this.requestPlainCaret(selStart, selEnd);
				} else {
					// Save silently: refresh SCM state and re-fetch the diff in the
					// background without toggling the loading overlay, so the editor
					// never unmounts (no screen flash). `edits` is cleared together
					// with the fresh `diff` inside refreshDiffSilent, keeping the
					// saved text on screen the whole time.
					const savedPath = this.selected.path;
					await this.loadStatus();
					if (this.selected && this.selected.path === savedPath && !this.selected.plain) {
						// refreshDiffSilent now lives in GitDiffEditor; invoke it
						// through the ref. Optional-chaining guards the moment the
						// editor is unmounted (e.g. a plain file is open instead).
						await this.$refs.GitDiffEditor.value?.refreshDiffSilent?.();
					}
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
		onRightCursor({ line, col } = {}) {
			if (line != null) this.cursorLine = line;
			if (col != null) this.cursorCol = col;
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
			/* Convert 1-based line/col (as reported by the diff editor) to a
			   UTF-16 code-unit offset for CodeMirror. Clamps to file bounds. */
			offsetAtLineCol(text, line, col) {
				const src = String(text || '');
				const targetLine = Math.max(1, Number(line) || 1);
				const targetCol = Math.max(1, Number(col) || 1);
				let start = 0;
				for (let n = 1; n < targetLine; n++) {
					const nl = src.indexOf('\n', start);
					if (nl < 0) return src.length;
					start = nl + 1;
				}
				const nl = src.indexOf('\n', start);
				const lineEnd = nl < 0 ? src.length : nl;
				return Math.min(start + targetCol - 1, lineEnd);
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
		/* Thin delegators: the state + logic live in ActivityBar, but keyboard
		   shortcuts and Welcome ($parent.setActivity) still call these. */
		setActivity(name) {
			this.ActivityBar?.setActivity?.(name);
		},
		toggleSidebar() {
			this.ActivityBar?.toggleSidebar?.();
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
							...this.currentStatus.staged,
							...this.currentStatus.changes,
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
					if (m) { this.setCommitMessage(m); commitFromEditor = true; }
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
					if (this.currentActivity !== 'search') this.setActivity('search');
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
				const inSearch = this.currentActivity === 'search';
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
				if ((e.key === 'Delete' || e.key === 'Backspace') && this.textSel) {
					if (this.deleteSelectedRows()) { e.preventDefault(); return; }
				}
				// Each line is its own contenteditable cell, so the browser cannot
				// merge a line with its neighbour. VSCode deletes the line break on
				// Delete-at-end / Backspace-at-start; replicate that here.
				if (!this.textSel) {
					const off = this.getCaretOffset(el);
					const len = el.textContent.length;
					if (e.key === 'Delete' && off >= len) {
						if (this.joinLineForward(el)) { e.preventDefault(); return; }
					} else if (e.key === 'Backspace' && off <= 0) {
						if (this.joinLineBackward(el)) { e.preventDefault(); return; }
					}
				}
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
			const root = this.currentStatus && this.currentStatus.root;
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
		// The CodeMirror find panel keeps its own history (the browser's
		// autofill popup is unreliable); it reads/writes this app-owned list.
		window.__leanFindHistory = {
			get: () => this.findHistory,
			add: (q) => {
				const v = String(q || '').trim();
				if (!v) return;
				this.findHistory = [v, ...this.findHistory.filter((x) => x !== v)].slice(0, 50);
			},
		};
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
		this._onPageHide = () => this.flushSettings();
		window.addEventListener('pagehide', this._onPageHide);
	},

	unmounted() {
		clearTimeout(this._editorSwitchCommitTimer);
		if (this.settingsTimer) clearTimeout(this.settingsTimer);
		if (this._beforeUnload) window.removeEventListener('beforeunload', this._beforeUnload);
		if (this._onPageHide) window.removeEventListener('pagehide', this._onPageHide);
		if (window.__leanFindHistory) delete window.__leanFindHistory;
		if (this._onEditorSwitchKeydown) window.removeEventListener('keydown', this._onEditorSwitchKeydown, true);
		if (this._onEditorSwitchKeyup) window.removeEventListener('keyup', this._onEditorSwitchKeyup, true);
		window.removeEventListener('blur', this.commitEditorSwitch);
		window.removeEventListener('keydown', this.onKeydown);
	},
});

const {
	currentStatus, selected, diff, diffLoading, openEditorsOpen,
	notice, expandedFolds, edits, saving,
	currentActivity, showWhitespace, foldsCollapsed,
	hasChanges, viewRows, selectedEntry, selectedDeleted,
	canEditRight, isDirty,
	loadStatus, selectFile, setView, openFileForEdit, previewExplorerFile, openTerminalFileAt, focusTerminalFolder,
	loadDiff, openDeletedFile, stashUntitled, restorePanelForEditor, trimOpenEditors, previewTab, pinnedPath,
	stageFile, unstageFile, stageAll, unstageAll, discardFile, discardAll, stageBlock, revertBlock, leftPanePct,
	doCommit, toggleFold,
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
	missingPaths, newUntitledFile, closeAllEditors,
	openCreatedFile, explorerRefreshKey,
	quickOpen,
	editorSwitch, selectEditorSwitch, cancelEditorSwitch,
	clearRightSelection,
	panelOpen, panelHeight, panelResizing, startPanelResize, sidebarWidth, sidebarResizing, startSidebarResize, panelMaximized, togglePanelMaximized, togglePanel, $refs,
} = self.globals;
</script>

<style scoped>
/* ---------- welcome / default page moved to Welcome.vue ---------- */

/* ---------- Search editor tab moved to SearchEditor.vue ---------- */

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
