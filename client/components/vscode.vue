<template>
  <div class="vscode-app">
    <div class="vscode-body">
      <!-- VSCode activity bar (entries contributed by the view SFCs) -->
      <ActivityBar :ref="$refs.ActivityBar" />

      <!-- Source Control sidebar (SCM view) -->
      <SourceControl v-show="currentActivity === 'scm'" :ref="$refs.SourceControl" />

      <!-- Explorer sidebar (VSCode file tree) -->
      <Explorer v-if="currentActivity === 'explorer'" :ref="$refs.Explorer" />

      <!-- Search sidebar (VSCode Search view) -->
      <Search v-else-if="currentActivity === 'search' && settingsLoaded" :ref="$refs.Search" />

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
            <OpenEditorTabs :ref="$refs.OpenEditorTabs" />
            <ActionToolbar
              v-if="selected && !searchEditorActive && !isPlainFile" />
          </div>
          <!-- Search editor body (its tab lives in the shared tab strip) -->
          <SearchEditor v-if="activeSearchEditor" />
          <template v-else-if="selected">
          <!-- Single editor for worktree files and one-sided Git snapshots.
               The breadcrumb path bar lives inside each editor. -->
          <CodeEditor v-if="isPlainFile" />
          <GitDiffEditor v-else :ref="$refs.GitDiffEditor" />
          </template>
          <Welcome v-else />
        </template>
        </div>

        <!-- Bottom panel: integrated terminal (Ctrl+J / Ctrl+`).
             TerminalPanel owns its visibility, height, sash and maximize state. -->
        <TerminalPanel :ref="$refs.TerminalPanel" />
      </main>
    </div>

    <!-- VSCode status bar -->
    <StatusBar />

    <!-- Ctrl+P quick open (VSCode quick pick) -->
    <QuickOpen v-if="quickOpen" />

    <!-- Alt+Arrow held editor switcher (release Alt to commit) -->
    <EditorSwitcher v-if="editorSwitch.open" />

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
import python from '../extensions/python.js';

console.log('import vscode.vue');

// Shared tab semantics used by both the tab strip and Open Editors.
import {
  baseName,
  tabActive as sharedTabActive,
  previewTabModel,
  previewTabSetting,
  pinPreviewTab,
} from "../js/editorTabs.js";
import { isDiffDirty, serializeDiffDraft, deleteDiffRows } from "../js/diffDraft.js";

/* Fallback used before SourceControl (which owns `status`) has mounted. */
const EMPTY_STATUS = { ok: false, root: '', branch: '', upstream: '', staged: [], changes: [], untracked: [], ahead: 0, behind: 0 };

/* Stable identity for an editor-tab entry (shared by Open Editor lists). */
function editorTabKey(tab) {
	if (!tab) return '';
	return tab.kind === 'search' ? `search:${tab.id}` : `${tab.kind}:${tab.path}`;
}

/* Single-sided patches contain the entire file. Only skip headers before
   the hunk, since a Lean comment can itself produce a "--- " patch line. */
function snapshotFromDiff(raw, prefix) {
	const out = [];
	let inHunk = false;
	let newline = true;
	for (const line of String(raw || '').split('\n')) {
		if (line.startsWith('@@')) { inHunk = true; continue; }
		if (!inHunk) continue;
		if (line.startsWith('\\')) newline = false;
		if (line.startsWith(prefix)) out.push(line.slice(1));
	}
	return out.join('\n') + (out.length && newline ? '\n' : '');
}

const self = new Vue({
	$refs: {
		GitDiffEditor: null,
		ActivityBar: null,
		SourceControl: null,
		Explorer: null,
		Search: null,
		TerminalPanel: null,
		OpenEditorTabs: null,
	},

	data() {
		return {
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
				plainCursorByPath: {}, // path -> { offset, end } remembered for tab switches
				previewTab: null,      // single italic preview tab: { path, staged }
				// Open Editors order, least-recently-used first; the active tab is
				// always promoted to the rear (stack top).
				tabOrder: [],
				// Explorer tree state is owned by Explorer.vue.
				missingPaths: {},        // open editor path -> true when gone from disk
				// Bottom-panel state (open/height/resizing/maximized) is owned by
				// TerminalPanel.vue; panelOpen/panelMaximized are computed views below.
				sidebarWidth: 260,
				sidebarResizing: false,
				textSel: null,          // cross-row selection in the editable diff pane: { anchor, focus } gIdx
				settingsLoaded: false,  // true once the browser cache has been applied
				settingsTimer: null,
				settingsDirty: false,   // a debounced save is pending (flushed on pagehide)
				settingsBaseline: null, // snapshot last written to localStorage
				// Search view state (query/options/hover) is owned and persisted by
				// Search.vue; the parent keeps only the search editor tabs below.
				// Search editors are ordinary editor tabs, one per query:
				// [{ id, query, options, results }]
				searchEditors: [],
				searchEditorActiveId: null,
				searchEditorSeq: 0,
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
		/* TerminalPanel owns the bottom panel; these two views drive the
		   editor-group maximize class before/after the child mounts. */
		readOnly() {
			return this.TerminalPanel?.readOnly !== false;
		},
		panelOpen() {
			return this.TerminalPanel?.enabled === true && this.TerminalPanel.panelOpen;
		},
		panelMaximized() {
			return this.TerminalPanel?.panelMaximized ?? false;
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
			return !this.readOnly && !!this.selected && !this.selected.staged && !this.selectedDeleted;
		},
		/* Keep the Index tab identity even when there is no HEAD pane. */
		isPlainFile() {
			return !!(this.selected?.plain || (this.selected?.staged &&
				this.diff?.path === this.selected.path && this.diff.indexAddition));
		},
		/* A file outside the repo (e.g. a Lean toolchain source under ~/.elan):
		   opened read-only through the external-file endpoint. */
		isExternalFile() {
			return !!(this.selected && this.selected.plain && this.selected.path.startsWith('/'));
		},
		/* Editor tab strip: ordered by tabOrder, least-recently-used first with
		   the active editor last. */
		editorTabs() {
			const byKey = new Map();
			const preview = previewTabModel(this.previewTab);
			if (preview) byKey.set(editorTabKey(preview), preview);
			for (const t of this.plainTabs) {
				const tab = { kind: 'plain', path: t.path, untitled: !!t.untitled };
				byKey.set(editorTabKey(tab), tab);
			}
			// The search editor is a normal editor tab (VSCode "Search: …");
			// several can be open, one per distinct query.
			for (const se of this.searchEditors) {
				const tab = {
					kind: 'search',
					id: se.id,
					path: se.id,
					label: `Search: ${String(se.query || '').trim()}`,
					active: se.id === this.searchEditorActiveId,
				};
				byKey.set(editorTabKey(tab), tab);
			}
			const tabs = [];
			const seen = new Set();
			for (const key of (this.tabOrder || [])) {
				if (seen.has(key) || !byKey.has(key)) continue;
				tabs.push(byKey.get(key));
				seen.add(key);
			}
			for (const [key, tab] of byKey) {
				if (!seen.has(key)) tabs.push(tab);
			}
			return tabs;
		},
		activeSearchEditor() {
			return this.searchEditors.find((e) => e.id === this.searchEditorActiveId) || null;
		},
		searchEditorActive() {
			return !!this.activeSearchEditor;
		},
		/* Identity of the active editor tab (search wins over the file selected
		   behind it). Empty when no editor is active. */
		activeTabKey() {
			if (this.activeSearchEditor) return editorTabKey({ kind: 'search', id: this.activeSearchEditor.id });
			if (!this.selected) return '';
			return editorTabKey({
				kind: this.selected.plain ? 'plain' : 'preview',
				path: this.selected.path,
			});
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
		/* UI state persisted in this browser (localStorage). */
		persistentSettings() {
			return {
				activity: this.currentActivity,
				panelOpen: this.TerminalPanel?.panelOpen ?? false,
				panelHeight: this.TerminalPanel?.panelHeight ?? 220,
				panelMaximized: this.TerminalPanel?.panelMaximized ?? false,
				sidebarWidth: this.sidebarWidth,
				viewAsTree: this.SourceControl?.viewAsTree ?? false,
				showWhitespace: this.showWhitespace,
				foldsCollapsed: this.foldsCollapsed,
				stagedOpen: this.SourceControl?.stagedOpen ?? true,
				changesOpen: this.SourceControl?.changesOpen ?? true,
				openEditorsOpen: this.openEditorsOpen,
				leftPanePct: this.leftPanePct,
				previewFile: previewTabSetting(this.previewTab),
				openFiles: this.plainTabs.filter((t) => !t.untitled).map((t) => t.path).filter((p) => !this.isCommitMsgPath(p)),
				tabOrder: this.editorTabs.map(editorTabKey),
				activeTab: this.selected
					? { kind: this.selected.plain ? 'plain' : 'preview', path: this.selected.path }
					: null,
				// Search editors are tabs too: persist each query + its options
				// (results are re-run on restore).
				searchEditors: this.searchEditors.map((e) => ({
					id: e.id, query: e.query, options: e.options || {},
				})),
				searchEditorActiveId: this.searchEditorActiveId,
				openCursorOffset: this.isPlainFile ? this.cursorOffset : 0,
			};
		},
	},

	watch: {
		/* Push the newly active editor to the rear of the Open Editors order. */
		activeTabKey(key) {
			if (key) this.promoteTabToEnd(key);
		},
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
					this.writeLocalSettings(snapshot);
				}, 400);
			},
		},
	},

	methods: {
		/* ---- helpers ---- */
		showNotice(text, type = 'ok') {
			this.notice = { text, type };
		},
		/* Move one editor tab to the rear (top) of the Open Editors list. */
		promoteTabToEnd(key) {
			if (!key) return;
			const keys = this.editorTabs.map(editorTabKey);
			const idx = keys.indexOf(key);
			if (idx < 0) return;
			const next = keys.filter((k) => k !== key);
			next.push(key);
			if (next.length === this.tabOrder.length && next.every((k, i) => k === this.tabOrder[i]))
				return;
			this.tabOrder = next;
		},
		promoteActiveTab() {
			this.promoteTabToEnd(this.activeTabKey);
		},
		/* Remember the caret/selection of the active plain file so switching
		   away and back restores its position. */
		rememberPlainCursor(offset, end) {
			const sel = this.selected;
			if (!sel || !sel.plain) return;
			const path = sel.path;
			const prev = this.plainCursorByPath[path];
			if (prev && prev.offset === offset && prev.end === end) return;
			this.plainCursorByPath = {
				...this.plainCursorByPath,
				[path]: { offset, end },
			};
		},

		/* ---- data loading ---- */
		/* SourceControl owns the status fetch + polling (it is always mounted).
		   This delegator keeps the save flows, Explorer refreshes and mount
		   working unchanged. */
		async loadStatus() {
			await this.SourceControl?.loadStatus?.();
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
						text = snapshotFromDiff(data && data.raw, '-');
					} else if (this.isExternalFile) {
						// Outside the repo (Lean toolchain sources): a read-only
						// endpoint serves the absolute path; there is no git diff.
						try {
							const { data } = await axios.get('api/file/external.json', {
								params: { path: this.selected.path },
							});
							if (data && data.ok) text = data.content;
							else this.showNotice(data?.error || `Unable to open ${baseName(this.selected.path)}`, 'err');
						} catch {
							this.showNotice(`Unable to open ${baseName(this.selected.path)}`, 'err');
						}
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
						const { line, col, endLine } = this._pendingDiffCursor;
						this._pendingDiffCursor = null;
						this._pendingCursorOffset = null;
						this._pendingCursorSelectionEnd = null;
						const off = this.offsetAtLineCol(this.plainText, line, col);
						// A pasted `#L18-L22` anchor selects that whole range.
						const end = endLine ? this.offsetAtLineCol(this.plainText, endLine, 1e9) : off;
						this.cursorLine = Math.max(1, Number(line) || 1);
						this.cursorCol = Math.max(1, Number(col) || 1);
						this.requestPlainCaret(off, Math.max(off, end));
					} else if (this._pendingCursorOffset != null) {
						const off = this._pendingCursorOffset;
						const end = this._pendingCursorSelectionEnd;
						this._pendingCursorOffset = null;
						this._pendingCursorSelectionEnd = null;
						this.requestPlainCaret(off, end == null ? off : end);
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
			const selection = this.selected;
			try {
				const { data } = await axios.get('api/git/diff.json', {
					params: { path: selection.path, staged: selection.staged ? 1 : 0 },
				});
				if (this.selected !== selection) return;
				if (selection.staged && data.ok && !data.binary && /^new file mode /m.test(data.raw)) {
					data.indexAddition = true;
					this.plainText = this.plainOriginal = snapshotFromDiff(data.raw, '+');
					this.cursorOffset = this.cursorSelectionEnd = 0;
				}
				this.diff = data;
			} catch (e) {
				if (this.selected !== selection) return;
				this.diff = { ok: false, error: String(e?.message || e) };
			} finally {
				if (this.selected === selection) this.diffLoading = false;
			}
		},

		/* Opening an SCM entry is implemented by SourceControl (it owns the click);
		   this delegator keeps status reconciliation working unchanged. */
		selectFile(f, staged) {
			return (this.SourceControl?.selectFile ?? (() => null))(f, staged);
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
			// Ctrl+P with a pasted `…Variance.lean#L18-L22` anchor: jump to that
			// range (the fragment itself is stripped by QuickOpen.vue).
			const fromLink = f.line ? { line: f.line, col: 1, endLine: f.endLine || 0 } : null;
			const jump = fromLink || fromDiff;
			this.openPlainTab(f.path, jump ? 0 : undefined, jump);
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
			this._pendingCursorSelectionEnd = 0;
			this._pendingDiffCursor = null;
			this.selected = { path: f.path, staged: !!staged, plain: true };
			this.promoteTabToEnd(editorTabKey({ kind: 'plain', path: f.path }));
			this.trimOpenEditors();
			return this.loadDiff();
		},
		/* Open (or focus) a pinned, non-italic tab for a plain editable file. */
		openPlainTab(path, cursorOffset, diffCursor = null, focusEditor = true) {
			if (!path) return;
			this.stashUntitled();
			// Any file editor wins over the search editor that may be showing.
			this.searchEditorActiveId = null;
			if (this.isUntitledPath(path)) { this.activateUntitled(path); return; }
			if (!this.plainTabs.some((t) => t.path === path)) this.plainTabs.push({ path });
			this.pinnedPath = path;
			const saved = cursorOffset == null ? this.plainCursorByPath[path] : null;
			const restoreOffset = cursorOffset == null ? (saved ? saved.offset : 0) : cursorOffset;
			const restoreEnd = cursorOffset == null ? (saved ? saved.end : restoreOffset) : restoreOffset;
			this.cursorOffset = 0;
			// A preview (single click) must not send a caret request: that is what
			// focuses CodeMirror and moves the keyboard caret out of the Explorer.
			this._pendingCursorOffset = focusEditor ? restoreOffset : null;
			this._pendingCursorSelectionEnd = focusEditor ? restoreEnd : null;
			this._pendingDiffCursor = focusEditor ? diffCursor : null;
			this.selected = { path, staged: false, plain: true };
			this.promoteTabToEnd(editorTabKey({ kind: 'plain', path }));
			this.trimOpenEditors();
			return this.loadDiff();
		},
		/* ---- untitled editors (Open Editors: New Untitled Text File, Ctrl+Alt+N) ---- */
		newUntitled() {
			if (this.readOnly) return;
			this.stashUntitled();
			let n = 1;
			while (this.plainTabs.some((t) => t.untitled && t.path === `Untitled-${n}.txt`)) n++;
			const name = `Untitled-${n}.txt`;
			this.plainTabs.push({ path: name, untitled: true, text: '' });
			this.activateUntitled(name);
			this.trimOpenEditors();
		},
		isUntitledPath(p) {
			return this.plainTabs.some((t) => t.untitled && t.path === p);
		},
		stashUntitled() {
			const sel = this.selected;
			if (!sel || !sel.untitled) return;
			const t = this.plainTabs.find((x) => x.path === sel.path);
			if (t) t.text = this.plainText;
		},
		activateUntitled(name) {
			const t = this.plainTabs.find((x) => x.path === name);
			this.pinnedPath = name;
			this.cursorOffset = 0;
			this._pendingCursorOffset = 0;
			this._pendingCursorSelectionEnd = 0;
			this.selected = { path: name, staged: false, plain: true, untitled: true };
			this.plainText = t ? t.text : '';
			this.plainOriginal = this.plainText;
			this.diff = null;
			this.diffLoading = false;
			this.edits = {};
			this.promoteTabToEnd(editorTabKey({ kind: 'plain', path: name }));
			this.requestPlainCaret(this.plainText.length);
		},
		async saveUntitled() {
			if (this.readOnly) return;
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
				this.promoteTabToEnd(editorTabKey({ kind: 'plain', path: p }));
				this.showNotice(`Saved ${baseName(p)}`, 'ok');
				await this.loadStatus();
				this.Explorer?.refreshDirs?.();
			} catch (e) {
				this.showNotice(`save failed: ${String(e?.message || e)}`, 'err');
			}
		},
		tabActive(tab) {
			return sharedTabActive(tab, this.selected, this.searchEditorActive);
		},
		/* Keep Open Editors at most the strip's openEditorsLimit. editorTabs is
		   least-recently-used first, so evict from the front; never close the
		   tab being activated. Returns evicted tab keys. */
		trimOpenEditors() {
			const limit = this.OpenEditorTabs?.openEditorsLimit ?? 20;
			let excess = this.editorTabs.length - limit;
			if (excess <= 0) return [];
			const activeKey = this.activeTabKey;
			const removed = [];
			const candidates = this.editorTabs.slice();
			for (const tab of candidates) {
				if (excess <= 0) break;
				const key = editorTabKey(tab);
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
		/* Reveal the last Open Editors entry when tab state exists but no
		   editor is active. The active editor lives at the rear of editorTabs. */
		activateFirstOpenEditor() {
			const tabs = this.editorTabs;
			const last = tabs[tabs.length - 1];
			if (!last) return;
			if (last.kind === 'search') {
				this.searchEditorActiveId = last.id;
				this.promoteTabToEnd(editorTabKey(last));
				return;
			}
			this.searchEditorActiveId = null;
			if (last.kind === 'plain') { this.openPlainTab(last.path); return; }
			this.pinnedPath = null;
			this.selected = { path: last.path, staged: !!last.staged };
			this.loadDiff();
			this.promoteTabToEnd(editorTabKey(last));
		},
		activateTab(tab) {
			if (!tab) return;
			const key = editorTabKey(tab);
			if (tab.kind === 'search') {
				if (this.searchEditorActiveId !== tab.id) {
					this.searchEditorActiveId = tab.id;
					this.restorePanelForEditor();
				}
				this.promoteTabToEnd(key);
				return;
			}
			// Returning from a search editor to the file that is still selected:
			// just show it again, keeping its unsaved edits.
			if (this.searchEditorActive) {
				const same = this.selected && this.selected.path === tab.path &&
					(tab.kind === 'plain' ? !!this.selected.plain : !this.selected.plain);
				if (same) {
					this.searchEditorActiveId = null;
					this.promoteTabToEnd(key);
					return;
				}
			}
			if (this.tabActive(tab)) {
				this.promoteTabToEnd(key);
				return;
			}
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.searchEditorActiveId = null;
			this.stashUntitled();
			if (tab.kind === 'plain') { this.openPlainTab(tab.path); return; }
			this.pinnedPath = null;
			this.cursorOffset = 0;
			this._pendingCursorOffset = null;
			this._pendingCursorSelectionEnd = null;
			this.selected = { path: tab.path, staged: !!tab.staged };
			this.loadDiff();
			this.promoteTabToEnd(key);
		},
		/* Close one search editor tab; the last remaining entry becomes active. */
		closeSearchTab(tab) {
			const id = tab && tab.id;
			this.searchEditors = this.searchEditors.filter((e) => e.id !== id);
			if (this.searchEditorActiveId !== id) return;
			this.searchEditorActiveId = null;
			const remaining = this.editorTabs;
			const next = remaining[remaining.length - 1] || null;
			if (next) this.activateTab(next);
		},

		pickPathFile(name) {
			if (!this.selected) return;
			const p = name;
			if (p === this.selected.path) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.pinnedPath = p;
			// No git baseline (unknown or untracked) → plain editable editor.
			const changeEntry = this.currentStatus.changes.find((f) => f.path === p);
			const stagedEntry = this.currentStatus.staged.find((f) => f.path === p);
			const entry = changeEntry || stagedEntry;
			const plain = !entry || !!entry.untracked;
			if (plain) { this.openPlainTab(p); return; }
			this.cursorOffset = 0;
			this._pendingCursorOffset = null;
			this._pendingCursorSelectionEnd = null;
			// Prefer the working-tree diff when it has unstaged changes. A file
			// that exists only in the index (e.g. a newly staged file) must open
			// the Index diff; `staged: false` would request an empty worktree diff.
			const staged = !changeEntry && !!stagedEntry;
			this.previewTab = { path: p, staged };
			this.selected = { path: p, staged };
			this.promoteTabToEnd(editorTabKey({ kind: 'preview', path: p }));
			this.trimOpenEditors();
			this.loadDiff();
		},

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
		/* Only the keys that changed since the last write are stored. */
		settingsPatch() {
			const snapshot = JSON.parse(JSON.stringify(this.persistentSettings));
			const base = this.settingsBaseline || {};
			const patch = {};
			for (const k of Object.keys(snapshot)) {
				if (JSON.stringify(snapshot[k]) !== JSON.stringify(base[k])) patch[k] = snapshot[k];
			}
			return { patch, snapshot };
		},

		/* A reload/close can beat the 400 ms save debounce, so flush a pending
		   write while the page is going away. localStorage is synchronous. */
		flushSettings() {
			if (!this.settingsLoaded || !this.settingsDirty) return;
			clearTimeout(this.settingsTimer);
			const { patch, snapshot } = this.settingsPatch();
			if (!Object.keys(patch).length) { this.settingsDirty = false; return; }
			this.writeLocalSettings(snapshot);
		},

		readLocalSettings() {
			try {
				const raw = JSON.parse(localStorage.getItem('lean.vscode.frontend') || 'null');
				return raw && typeof raw === 'object' ? raw : null;
			} catch {
				return null;
			}
		},

		writeLocalSettings(snapshot) {
			const saved = snapshot || JSON.parse(JSON.stringify(this.persistentSettings));
			try { localStorage.setItem('lean.vscode.frontend', JSON.stringify(saved)); } catch { /* private mode */ }
			this.settingsBaseline = saved;
			this.settingsDirty = false;
		},

		loadSettings() {
			const keys = ['activity', 'panelOpen', 'panelHeight', 'panelMaximized', 'sidebarWidth', 'viewAsTree', 'showWhitespace', 'foldsCollapsed', 'stagedOpen', 'changesOpen', 'openEditorsOpen', 'leftPanePct'];
			try {
				const s = this.readLocalSettings() || {};
				for (const k of keys) {
					if (k === 'activity') {
						// ActivityBar owns this field; push the restored value into it.
						if (s.activity !== undefined && this.$mounted?.ActivityBar) this.ActivityBar.activity = s.activity;
						continue;
					}
					if (k === 'panelOpen' || k === 'panelHeight' || k === 'panelMaximized') {
						// TerminalPanel owns the bottom-panel layout state.
						if (s[k] !== undefined && this.$mounted?.TerminalPanel) {
							this.TerminalPanel[k] = k === 'panelHeight'
								? (Number(s[k]) || 220) : !!s[k];
						}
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
					const openOffset = Number(s.openCursorOffset) || 0;
					this._pendingCursorOffset = openOffset;
					this._pendingCursorSelectionEnd = openOffset;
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
				// Restore the saved Open Editors order, then append any tabs added
				// by older sessions that did not persist tabOrder.
				const existingKeys = [];
				if (this.previewTab) existingKeys.push(editorTabKey({ kind: 'preview', path: this.previewTab.path }));
				for (const t of this.plainTabs) existingKeys.push(editorTabKey({ kind: 'plain', path: t.path }));
				for (const e of this.searchEditors) existingKeys.push(editorTabKey({ kind: 'search', id: e.id }));
				const existing = new Set(existingKeys);
				const savedOrder = Array.isArray(s.tabOrder)
					? s.tabOrder.filter((k) => typeof k === 'string' && existing.has(k))
					: [];
				const seen = new Set();
				this.tabOrder = savedOrder.concat(existingKeys).filter((k) => {
					if (seen.has(k)) return false;
					seen.add(k);
					return true;
				});
				// A saved session can have tabs but no active selection (activeTab
				// null, or a stale preview). Activate the last tab instead of
				// leaving the welcome page up with a non-empty Open Editors list.
				if (!this.selected && !this.activeSearchEditor && this.editorTabs.length)
					this.activateFirstOpenEditor();
				this.promoteActiveTab();
				this.trimOpenEditors();
				for (const e of this.searchEditors) this.runSearchEditorQuery(e.id);
			} catch { /* unreadable cache → keep defaults */ }
			this.settingsLoaded = true;
			this.settingsBaseline = JSON.parse(JSON.stringify(this.persistentSettings));
		},
		/* Opening a file while the panel is maximized must reveal the editor
		   (real VSCode restores the editor area when a file is opened). The
		   terminal stays open at its normal size. */
		restorePanelForEditor() {
			this.TerminalPanel?.restorePanelForEditor?.();
		},
		/* Open/close the bottom panel (Ctrl+J / Ctrl+`). */
		togglePanel() {
			this.TerminalPanel?.togglePanel?.();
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
			if (this.readOnly) throw new Error('Read-only workspace');
			const { data } = await axios.post('api/git/' + endpoint, body);
			return data;
		},

		/* Commit message lives in SourceControl (it owns the SCM input). */
		setCommitMessage(text) {
			if (this.SourceControl) this.SourceControl.commitMessage = String(text || '');
		},

		/* Committing is implemented by SourceControl (it owns the SCM input);
		   this delegator keeps programmatic callers — the commit-message editor
		   close flow — working unchanged. */
		doCommit(mode = 'commit') {
			if (this.readOnly) return;
			return this.SourceControl?.doCommit?.(mode);
		},

		/* ---- editable right pane (VSCode-style) ----
		   The right-side cells are contenteditable. Cell text is driven by the
		   row's original text in the template (so typing never re-renders and the
		   cursor never jumps); edits are tracked in `edits[gIdx]` purely for dirty
		   detection, save reconstruction, and restoring after a fold re-render. */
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
			if (this.readOnly || this.selected?.staged || this.selectedDeleted) return;
			if (this.saving) return;
			// External files (toolchain sources) are read-only.
			if (this.isExternalFile) return;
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
		/* Ask CodeEditor.vue to focus and place the caret/selection. */
		requestPlainCaret(offset = 0, end = offset) {
			this.plainCaret = {
				offset, end,
				nonce: (this._plainCaretNonce = (this._plainCaretNonce || 0) + 1),
			};
		},
		/* Extension host API (client/extensions). */
		extensionContext() {
				return {
					languageId: this.fileLanguage,
					path: this.selected && this.selected.path,
					getCurrentLine: () => this.currentEditorLine(),
					getCaretLine: () => this.cursorLine,
					getCaretColumn: () => this.cursorCol,
					readFile: async path => {
						if (this.isPlainFile && path === this.selected?.path) return this.plainText;
						try {
							const { data } = await axios.get('api/git/file.json', { params: { path } });
							return data?.ok ? data.content : null;
						} catch { return null; }
					},
					openFile: (rel) => this.openExtensionFile(rel),
					openFileAt: (rel, line, col) => this.openExtensionFileAt(rel, line, col),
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
			/* Open a project or toolchain source at a 1-based line/column. */
			async openExtensionFileAt(path, line, col) {
				const endpoint = path.startsWith('/') ? 'api/file/external.json' : 'api/git/file.json';
				try {
					const { data } = await axios.get(endpoint, { params: { path } });
					if (!data || !data.ok) return false;
				} catch (e) {
					return false;
				}
				if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return false;
				this.restorePanelForEditor();
				await this.openPlainTab(path, 0, {
					line: Math.max(1, Number(line) || 1),
					col: Math.max(1, Number(col) || 1),
				});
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
				this._pendingCursorSelectionEnd = null;
				this.selected = null;
				this.diff = null;
				this.diffLoading = false;
				this.edits = {};
				this.expandedFolds = {};
				// Pop the current editor; the last remaining Open Editors entry
				// becomes the new active editor.
				const remaining = this.editorTabs;
				const next = remaining[remaining.length - 1] || null;
				if (next) this.activateTab(next);
				if (commitFromEditor) this.doCommit();
			},
			openFile() {
				const rows = (this.diff && this.diff.rows) || [];
				const text = rows.filter(r => r.right).map(r => r.right.text).join('\n');
				if (!text) return;
				const url = URL.createObjectURL(new Blob([text + '\n'], { type: 'text/plain' }));
				window.open(url, '_blank');
			},
			onKeydown(e) {
				// Bottom panel toggle (VSCode: Ctrl+`); Ctrl+J also accepted.
				// These stay global so they work even while the terminal is focused.
				if (this.TerminalPanel?.enabled === true && (e.ctrlKey || e.metaKey) && !e.shiftKey && !e.altKey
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
					this.$nextTick(() => this.Search?.toggleDetails?.());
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
			// VSCode "Copy Path of Active File" (Shift+Alt+C). The active editor
			// wins whenever the editor or its tab strip has focus. A search result
			// row under the pointer is copied only while the Search sidebar itself
			// owns focus (its input/results); Search also clears that hover path on
			// mouseleave/unmount, so a stale hover can never override the open file.
			if (e.altKey && e.shiftKey && (e.key === 'c' || e.key === 'C')) {
				const el = document.activeElement;
				const inDiffCell = el && el.matches && el.matches('td.code.new[contenteditable="true"]');
				const inPlain = !!(el && el.closest && el.closest('.plain-editor'));
				const inSearch = this.currentActivity === 'search';
				const searchFocused = !!(el && el.closest && el.closest('.search-view'));
				let target = null;
				if (inDiffCell || inPlain) {
					target = this.selected ? this.selected.path : null;
				} else if (inSearch && searchFocused) {
					target = this.Search?.searchFocusPath || (this.selected ? this.selected.path : null);
				} else if (this.selected) {
					target = this.selected.path;
				}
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
						const pane = target.closest && target.closest('.d2h-pane');
						const scrollLeft = pane ? pane.scrollLeft : 0;
						target.focus();
						target.scrollIntoView({ block: 'nearest' });
						// scrollIntoView also scrolls horizontally; for a wide code cell
						// "nearest" aligns its left edge with the pane and hides the
						// line-number gutter. Keep the current horizontal offset.
						if (pane) pane.scrollLeft = scrollLeft;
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
		/* VSCode "Copy Path of Active File": path relative to the repo root. */
		copyPathToClipboard(pathOverride) {
			let rel = pathOverride || (this.selected && this.selected.path);
			if (!rel) return;
			rel = String(rel).replace(/\\/g, '/');
			const root = this.currentStatus && this.currentStatus.root;
			if (root) {
				const prefix = String(root).replace(/\\/g, '/').replace(/\/+$/, '') + '/';
				if (rel.startsWith(prefix)) rel = rel.slice(prefix.length);
			}
			const done = () => this.showNotice('Copied: ' + rel, 'ok');
			if (navigator.clipboard && navigator.clipboard.writeText) {
				navigator.clipboard.writeText(rel).then(done).catch(() => this.copyTextFallback(rel, done));
			} else {
				this.copyTextFallback(rel, done);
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
		this._extensions = new ExtensionHost().register(lean4).register(javascript).register(python);
	},

	mounted() {
		this.loadStatus();
		this.loadSettings();
		// Capture phase: CodeMirror's keymap must not consume these chords.
		// Alt+Left/Right preview the previous/next Open Editors entry and
		// override the browser's Back/Forward navigation. Repeated arrows walk
		// the list; releasing Alt activates the highlighted entry.
		this._onEditorSwitchKeydown = (e) => {
			const ctrl = e.ctrlKey || e.metaKey;
			// Ctrl+N is reserved by the browser (new tab). Ctrl+Alt+N opens
			// an untitled text file instead. e.code stays KeyN while Alt is held.
			if (!this.readOnly && ctrl && e.altKey && !e.shiftKey && (e.code === 'KeyN' || e.key === 'n' || e.key === 'N')) {
				e.preventDefault();
				e.stopPropagation();
				this.newUntitled();
				return;
			}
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
		window.addEventListener('keydown', this.onKeydown, true);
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
		if (this._onEditorSwitchKeydown) window.removeEventListener('keydown', this._onEditorSwitchKeydown, true);
		if (this._onEditorSwitchKeyup) window.removeEventListener('keyup', this._onEditorSwitchKeyup, true);
		window.removeEventListener('blur', this.commitEditorSwitch);
		window.removeEventListener('keydown', this.onKeydown, true);
	},
});

const {
	selected,
	currentActivity,
	isPlainFile, editorTabs,
	settingsLoaded,
	activeSearchEditor, searchEditorActive,
	quickOpen,
	editorSwitch,
	panelOpen, panelMaximized, sidebarResizing, startSidebarResize, $refs,
} = self.globals;
</script>

<style scoped>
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

/* ---------- bottom panel: sash/panel styles live in TerminalPanel.vue ---------- */
/* Maximized panel: hide the entire editor group (file tab, breadcrumb,
   content) so the panel fills the main area — matches real VSCode. */
.main.panel-maximized .editor-group { display: none; }
</style>
