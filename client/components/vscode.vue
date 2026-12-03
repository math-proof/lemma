<template>
  <div class="git-app">
    <div class="git-body">
      <!-- VSCode activity bar -->
      <div class="activity-bar">
        <div class="ab-icon" :class="{ active: activity === 'explorer' }" title="Explorer (Ctrl+Shift+E)" @click="clickActivity('explorer')">
          <span class="codicon codicon-files" aria-hidden="true"></span>
        </div>
        <div class="ab-icon" :class="{ active: activity === 'search' }" title="Search (Ctrl+Shift+F)" @click="clickActivity('search')">
          <span class="codicon codicon-search" aria-hidden="true"></span>
        </div>
        <div class="ab-icon" :class="{ active: activity === 'scm' }" title="Source Control (Ctrl+Shift+G)" @click="clickActivity('scm')">
          <span class="codicon codicon-source-control" aria-hidden="true"></span>
          <span v-if="totalChanges" class="ab-badge">{{ totalChanges }}</span>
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
        v-else-if="activity === 'search'"
        :sidebar-width="sidebarWidth"
        :status="status"
        :open-paths="searchOpenPaths"
        :history="searchHistory"
        :details-open="searchDetailsOpen"
        :editor-open="searchEditorOpen"
        @open-result="openSearchResult"
        @open-editor="openSearchEditorFromChild"
        @editor-sync="syncSearchEditor"
        @focus-path="searchFocusPath = $event"
        @history="searchHistory = $event"
        @details-open="searchDetailsOpen = !searchDetailsOpen"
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
        <!-- Search editor tab (VSCode "Open New Search Editor") -->
        <template v-if="searchEditorOpen">
          <div class="search-editor">
            <div class="se-tabbar">
              <div class="se-tab">
                <span class="codicon codicon-search se-tab-icon" aria-hidden="true"></span>
                <span class="se-tab-name">{{ searchEditorQuery || 'Search' }}</span>
                <button class="tab-close" title="Close" @click="closeSearchEditor()">×</button>
              </div>
            </div>
            <div class="se-body">
              <div v-if="searchEditorResults" class="se-summary">
                {{ searchEditorResults.total }} results in {{ searchEditorResults.fileCount }} files
              </div>
              <div v-for="f in (searchEditorResults ? searchEditorResults.files : [])" :key="f.path" class="se-file">
                <div class="se-file-head">
                  <span class="se-file-name">{{ f.path }}</span>
                  <span class="sr-count">{{ f.matches.length }}</span>
                </div>
                <div v-for="m in f.matches" :key="m.line" class="se-match" @click="openSearchResult(f.path, m.line)">
                  <span class="sr-line">{{ m.line }}</span>
                  <span class="sr-text">{{ m.text }}</span>
                </div>
              </div>
              <div v-if="!searchEditorResults || !searchEditorResults.files.length" class="empty">No results found.</div>
            </div>
          </div>
        </template>
        <template v-else>
        <Welcome v-if="!selected" @activity="setActivity" />
        <template v-else>
          <div class="diff-tabs">
            <div class="tabs-strip">
            <div v-for="tab in editorTabs" :key="tab.kind + ':' + tab.path"
                 class="tab-side" :class="{ active: tabActive(tab), dirty: tabActive(tab) && isDirty }"
                 :title="tabTooltip(tab)"
                 @click="activateTab(tab)">
              <svg class="tab-icon" viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M9 1.5H4.5c-.55 0-1 .45-1 1v11c0 .55.45 1 1 1h7c.55 0 1-.45 1-1V5z"/><path d="M9 1.5V5h3.5"/></svg>
              <span class="tab-name" :class="{ preview: tab.kind === 'preview', deleted: (tabActive(tab) && selectedDeleted) || tabMissing(tab) }">{{ baseName(tab.path) }}<template v-if="tab.kind === 'preview'"> {{ tab.staged ? '(Index)' : '(Working Tree)' }}</template></span>
              <span v-if="tabActive(tab) && selected.staged" class="tab-lock codicon codicon-lock" title="Read Only (staged)" aria-hidden="true"></span>
              <span v-if="tabActive(tab) && isDirty" class="dirty-dot" title="Unsaved changes — Ctrl+S to save"></span>
              <span v-if="tabActive(tab) && (selectedDeleted || missingPaths[tab.path])" class="tab-deleted">(Deleted)</span>
              <button class="tab-close" title="Close (Ctrl+Alt+W)" @click.stop="closeTab(tab)">×</button>
            </div>
            </div>
            <div v-if="!isPlainFile" class="diff-toolbar">
              <button class="tb-btn" title="Open File" @click="openFile()">
                <svg viewBox="0 0 16 16" width="16" height="16" fill="none" stroke="currentColor" stroke-width="1.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M8.5 1.5H4.3C3.58 1.5 3 2.08 3 2.8v10.4c0 .72.58 1.3 1.3 1.3h4.2"/><path d="M8.5 1.5v3.5H12"/><path d="M8.5 5 12 1.5"/><path d="M9.3 12h4.2M11.8 10.2 13.8 12l-2 1.8"/></svg>
              </button>
              <button class="tb-btn" title="Previous Change (Shift+Alt+F5)" @click="gotoChange(-1)">
                <svg viewBox="0 0 16 16" width="16" height="16" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M8 13V4M4 8l4-4 4 4"/></svg>
              </button>
              <button class="tb-btn" title="Next Change (Alt+F5)" @click="gotoChange(1)">
                <svg viewBox="0 0 16 16" width="16" height="16" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M8 3v9M4 8l4 4 4-4"/></svg>
              </button>
              <button class="tb-btn" :class="{ active: showWhitespace }" title="Show Leading/Trailing Whitespace Differences" @click="toggleWhitespace()">
                <svg viewBox="0 0 16 16" width="16" height="16" fill="currentColor" aria-hidden="true"><path d="M9 2h4.5v1.8H11V14H9.2V3.8H7.8V14H6V7.4C4.34 7.4 3 6.06 3 4.7 3 3.34 4.34 2 6 2h3z"/></svg>
              </button>
              <button class="tb-btn" :class="{ active: foldsCollapsed }" title="Toggle Collapse Unchanged Regions" @click="toggleAllFolds()">
                <svg viewBox="0 0 16 16" width="16" height="16" fill="none" stroke="currentColor" stroke-width="1.1" stroke-linejoin="round" aria-hidden="true"><path d="M8 3.2 3 2v10l5 1.2 5-1.2V2L8 3.2z"/><path d="M8 3.2v10"/></svg>
              </button>
            </div>
          </div>
          <div class="diff-pathbar">
            <template v-for="(seg, idx) in pathParts" :key="idx">
              <span v-if="idx" class="pb-sep">›</span>
              <span class="pb-file-wrap">
                <button class="pb-file" :class="{ deleted: idx === pathParts.length - 1 && (selectedDeleted || missingPaths[selected.path]) }" :title="selected.path" @click.stop="togglePathMenu(idx)">{{ seg }}<span v-if="idx === pathParts.length - 1" class="pb-caret">⌄</span></button>
                <div v-if="pathMenuIdx === idx" class="path-menu" @click.stop>
                  <div v-for="row in menuRows" :key="row.kind + ':' + row.path"
                       class="path-menu-item" :class="{ 'path-menu-dir': row.kind === 'dir', active: row.kind === 'file' && row.path === selected.path }"
                       :style="{ paddingLeft: (8 + row.depth * 14) + 'px' }"
                       @click="row.kind === 'dir' ? toggleMenuFolder(row.path) : pickMenuFile(row)">
                    <span v-if="row.kind === 'dir'" class="pm-chevron" :class="{ open: row.open }">›</span>
                    {{ row.name }}
                  </div>
                  <div v-if="!menuRows.length" class="path-menu-empty">No entries</div>
                </div>
              </span>
            </template>
            <span v-if="selectedDeleted || missingPaths[selected.path]" class="pathbar-deleted"> (Deleted)</span>
          </div>

          <!-- file with no git changes: plain single editor (editable) -->
          <CodeEditor v-if="isPlainFile" :text="plainText" :path="selected.path"
                      :caret="plainCaret"
                      @input="onPlainInput" @cursor="onEditorCursor" />
          <div v-else-if="diffLoading" class="empty">loading…</div>
          <div v-else-if="diff && diff.binary" class="empty">Binary file — diff not shown.</div>
          <div v-else-if="!diff || !diff.rows || !diff.rows.length" class="empty">
            No {{ selected.staged ? 'staged' : 'working tree' }} changes in this file.
          </div>
          <GitDiff v-else
                   :rows="viewRows"
                   :edits="edits"
                   :sel-range="rightSelRange"
                   :left-pane-pct="leftPanePct"
                   :can-edit-right="canEditRight"
                   :active-block-g-idx="activeBlockGIdx"
                   @fold-toggle="toggleFold"
                   @edit="onRightInput"
                   @right-focus="onRightFocus"
                   @right-blur="onRightBlur"
                   @right-cursor="onRightCursor"
                   @clear-selection="clearRightSelection"
                   @stage-block="stageBlock"
                   @revert-block="revertBlock"
                   @resize="leftPanePct = $event" />
        </template>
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
    <div class="status-bar">
      <div class="sb-left">
        <span class="sb-item sb-branch" title="Checkout branch">
          <svg viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" aria-hidden="true">
            <circle cx="5" cy="3" r="1.6"/><circle cx="5" cy="13" r="1.6"/><circle cx="11" cy="5.5" r="1.6"/>
            <path d="M5 4.6v6.8M5 7.5c0-1.6 1.2-2.4 3-2.4h1.4"/>
          </svg>
          {{ status.branch || '(no branch)' }}{{ hasChanges ? '*' : '' }}
        </span>
        <span v-if="status.ahead || status.behind" class="sb-item sb-sync" title="Synchronize Changes">
          <svg viewBox="0 0 16 16" width="13" height="13" fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
            <path d="M2.5 8a5.5 5.5 0 0 1 9.4-3.9L14 6"/><path d="M14 2.5V6h-3.5"/>
            <path d="M13.5 8a5.5 5.5 0 0 1-9.4 3.9L2 10"/><path d="M2 13.5V10h3.5"/>
          </svg>
          {{ status.behind }}↓ {{ status.ahead }}↑
        </span>
      </div>
      <div class="sb-right" v-if="selected">
        <span class="sb-item sb-blame" :title="blameTooltip">
          <svg class="sb-blame-icon" viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.2" aria-hidden="true">
            <circle cx="8" cy="8" r="2.9"/><path d="M8 1.4v3.7M8 10.9v3.7"/>
          </svg>
          {{ blameText }}
        </span>
        <span class="sb-item" title="Go to Line/Column">Ln {{ cursorLine }}, Col {{ cursorCol }}</span>
        <span class="sb-item" title="Select Indentation">Spaces: 2</span>
        <span class="sb-item" title="Select Encoding">UTF-8</span>
        <span class="sb-item" title="Select End of Line Sequence">LF</span>
        <span class="sb-item" title="Language Mode">{}</span>
        <span class="sb-item" title="Select Language Mode">{{ fileLanguage }}</span>
      </div>
    </div>

    <!-- Ctrl+P quick open (VSCode quick pick) -->
    <div v-if="quickOpen" class="quick-open-backdrop" @click="closeQuickOpen()">
      <div class="quick-open" @click.stop>
        <div class="quick-open-field">
          <input class="quick-open-input" v-model="quickQuery" spellcheck="false"
                 placeholder="Search files by name (append : to go to line or @ to go to symbol), or paste a link"
                 @input="quickIndex = 0" @keydown="onQuickKeydown" />
        </div>
        <div class="quick-open-list">
          <div v-for="(row, i) in quickRows" :key="row" class="quick-open-item"
               :class="{ active: i === quickIndex }" @mousemove="quickIndex = i" @click="pickQuick(row)">
            <span class="codicon codicon-file qo-icon" aria-hidden="true"></span>
            <span class="qo-name">{{ quickBase(row) }}</span>
            <span class="qo-dir">{{ quickDir(row) }}</span>
          </div>
          <div v-if="!quickRows.length" class="quick-open-empty">
            {{ quickLoading ? 'Loading…' : 'No matching files' }}
          </div>
        </div>
      </div>
    </div>

    <!-- Global notification toast (visible from every sidebar/view). -->
    <transition name="fade">
      <div v-if="notice" class="notice global-notice" :class="notice.type">{{ notice.text }}</div>
    </transition>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
// Bottom panel (xterm.js PTY terminal) lives in its own SFC.
import TerminalPanel from "./TerminalPanel.vue";
// Source Control sidebar lives in its own SFC.
import SourceControl from "./SourceControl.vue";
// Search sidebar lives in its own SFC.
import Search from "./Search.vue";
// Explorer sidebar lives in its own SFC.
import Explorer from "./Explorer.vue";
// Plain (non-diff) code editor lives in its own SFC.
import CodeEditor from "./CodeEditor.vue";
// Side-by-side diff view lives in its own SFC.
import GitDiff from "./GitDiff.vue";
// Empty-state (no file open) welcome page lives in its own SFC.
import Welcome from "./Welcome.vue";
// VSCode-style extension host + language extensions (client/extensions).
import ExtensionHost from '../extensions/host.js';
import lean4 from '../extensions/lean4.js';
import javascript from '../extensions/javascript.js';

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
			// Ctrl+P quick open
			quickOpen: false,
			quickQuery: '',
			quickFiles: [],
			quickIndex: 0,
			quickLoading: false,
			notice: null,       // { text, type: 'ok'|'err' }
			expandedFolds: {},  // fold-key -> true for unfolded unchanged regions
			edits: {},          // diff.rows index -> edited text (right pane, unsaved)
			saving: false,
			viewAsTree: false,  // sidebar file list: flat list (false) vs folder tree (true)
			treeOpen: {},       // folder path -> false when collapsed (folders default open)
				activity: 'scm', // 'welcome' | 'explorer' | 'search' | 'scm'  (Source Control shown by default)
				showWhitespace: false,
				changeIdx: -1,
				leftPanePct: 50,   // left pane width share, changed by dragging the splitter
				syncing: false,        // a "Sync Changes" push is in flight (button dims)
				activeBlockGIdx: null, // gIdx of the change block whose actions are shown (focused line)
				pathMenuIdx: null,     // breadcrumb segment whose dropdown is open
				menuRoot: '',           // root folder of the open breadcrumb dropdown
				menuData: {},           // lazily loaded children: dir path -> { dirs, files }
				menuTreeOpen: {},       // expanded folder paths inside the dropdown tree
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
				searchEditorOpen: false,
				searchEditorQuery: '',
				searchEditorResults: null,
				searchDetailsOpen: false,
				searchHistory: [],
		};
	},

	computed: {
		/* Breadcrumb segments for the file path shown above the diff. */
		pathParts() {
			return this.selected && this.selected.path ? this.selected.path.split('/') : [];
		},
		/* Name to highlight in the open breadcrumb dropdown (the current segment
		   when the dropdown shows that segment's own parent folder). */
		menuActiveName() {
			if (this.pathMenuIdx == null) return null;
			const parent = this.pathParts.slice(0, this.pathMenuIdx).join('/');
			return this.menuRoot === parent ? this.pathParts[this.pathMenuIdx] : null;
		},
		/* Flattened rows of the breadcrumb dropdown tree (folders expand inline). */
		menuRows() {
			const rows = [];
			const walk = (dir, depth) => {
				const d = this.menuData[dir];
				if (!d) return;
				for (const name of d.dirs || []) {
					const path = dir ? `${dir}/${name}` : name;
					const open = !!this.menuTreeOpen[path];
					rows.push({ kind: 'dir', name, path, depth, open });
					if (open) walk(path, depth + 1);
				}
				for (const name of d.files || []) {
					rows.push({ kind: 'file', name, path: dir ? `${dir}/${name}` : name, depth, open: false });
				}
			};
			walk(this.menuRoot, 0);
			return rows;
		},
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
			for (const t of this.plainTabs) tabs.push({ kind: 'plain', path: t.path });
			return tabs;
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
		/* Filtered file list for Ctrl+P quick open (VSCode "Go to File").
		   Ranking: basename prefix > basename substring > full-path substring
		   > fuzzy subsequence. Empty query lists every file, path-sorted. */
			quickRows() {
				const files = this.quickFiles;
				const q = String(this.quickQuery || '').trim().toLowerCase();
				if (!q) return files.slice(0, 100);
				const score = (p) => {
					const lower = p.toLowerCase();
					const base = lower.slice(lower.lastIndexOf('/') + 1);
					if (base.startsWith(q)) return 0;
					if (base.includes(q)) return 1;
					if (lower.includes(q)) return 2;
					// An absolute path pasted from the OS (e.g.
					// /home/user/repo/Lemma/.../Lt.lean) ends with the repo-relative
					// path, so match the suffix instead of requiring substring.
					if (q.endsWith(lower)) return 2;
					// subsequence match ("vsc" → "vue/vscode.vue")
					let i = 0;
					for (const ch of lower) {
						if (ch === q[i]) i++;
						if (i === q.length) break;
					}
					return i === q.length ? 3 : -1;
				};
				const scored = [];
				for (const p of files) {
					const s = score(p);
					if (s >= 0) scored.push({ p, s, len: p.length });
				}
				scored.sort((a, b) => (a.s - b.s) || (a.len - b.len) || a.p.localeCompare(b.p));
				return scored.slice(0, 100).map((x) => x.p);
			},
			/* File paths currently open in the editor (Search "only open editors"). */
			searchOpenPaths() {
				return this.editorTabs.map((t) => t.path);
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
				openCursorOffset: this.isPlainFile ? this.cursorOffset : 0,
			};
		},
	},

	watch: {
		selected() { this.$nextTick(() => { this.revealActiveTab(); }); },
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
						else { this.selected = null; this.diff = null; }
					}
				}
			} catch (e) { /* keep previous status; transient */ }
			this.refreshMissingPaths();
		},

		async loadDiff() {
			if (!this.selected) { this.diff = null; this.edits = {}; this.activeBlockGIdx = null; this.pathMenuIdx = null; return; }
			this.diffLoading = true;
			this.expandedFolds = {};
			this.edits = {}; // discard unsaved in-DOM edits; fresh diff from disk
			this.activeBlockGIdx = null;
			this.pathMenuIdx = null;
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
			this.pinnedPath = null;
			this.previewTab = { path: f.path, staged: !!staged };
			this.selected = { path: f.path, staged: !!staged };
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
			if (this.isUntitledPath(path)) { this.activateUntitled(path); return; }
			if (!this.plainTabs.some((t) => t.path === path)) this.plainTabs.push({ path });
			this.pinnedPath = path;
			this.cursorOffset = 0;
			this._pendingCursorOffset = cursorOffset;
			this.selected = { path, staged: false, plain: true };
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
		tabMissing(tab) {
			return !!(tab && this.missingPaths[tab.path]);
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
			if (!this.selected) return false;
			return this.selected.path === tab.path &&
				(tab.kind === 'plain' ? !!this.selected.plain : !this.selected.plain);
		},
		/* Keep the active tab visible when the strip overflows: VSCode scrolls
		   the tab bar so a newly opened file's tab is never clipped off-screen. */
		revealActiveTab() {
			if (!this.$el || typeof this.$el.querySelector !== 'function') return;
			const strip = this.$el.querySelector('.tabs-strip');
			if (!strip) return;
			const active = strip.querySelector('.tab-side.active');
			if (!active) return;
			const s = strip.getBoundingClientRect();
			const a = active.getBoundingClientRect();
			if (a.left < s.left) strip.scrollLeft -= (s.left - a.left + 1);
			else if (a.right > s.right) strip.scrollLeft += (a.right - s.right + 1);
		},
		/* Editor-tab tooltip: home-shortened absolute path + git decoration,
		   e.g. "~/github/lean/Lemma/Foo.lean•Modified". */
		tabTooltip(tab) {
			if (!tab || !tab.path) return '';
			if (this.isUntitledPath(tab.path)) return tab.path;
			const root = ((this.status && this.status.root) || '').replace(/^\/home\/[^/]+/, '~');
			const abs = root ? `${root}/${tab.path}` : tab.path;
			const label = this.gitStatusLabel(tab.path, !!(tab.kind === 'preview' && tab.staged));
			return label ? `${abs}\u2022${label}` : abs;
		},
		/* Git decoration label for a path ("Modified", "Untracked", …). */
		gitStatusLabel(path, preferStaged) {
			const s = this.status || {};
			const find = (list) => (list || []).find((f) => f && f.path === path);
			const label = (f) => (f.untracked ? 'Untracked' : this.statusLetterLabel(f.y || f.x));
			if (preferStaged) {
				const staged = find(s.staged);
				if (staged) return label(staged);
			}
			const changed = find(s.changes);
			if (changed) return label(changed);
			const staged = find(s.staged);
			return staged ? label(staged) : '';
		},
		statusLetterLabel(letter) {
			switch (letter) {
				case 'A': return 'Added';
				case 'D': return 'Deleted';
				case 'R': return 'Renamed';
				case 'C': return 'Copied';
				case 'T': return 'Type Changed';
				case 'U': return 'Unmerged';
				case 'M': return 'Modified';
				default: return '';
			}
		},
		activateTab(tab) {
			if (!tab || this.tabActive(tab)) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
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
			if (!this.tabActive(tab)) {
				if (tab.kind === 'plain') this.plainTabs = this.plainTabs.filter((t) => t.path !== tab.path);
				else if (this.previewTab && this.previewTab.path === tab.path) this.previewTab = null;
				return;
			}
			this.closeFile();
		},

		/* Breadcrumb dropdowns: each segment lists its sibling entries (folders +
		   files) in the segment's parent folder — like VSCode's breadcrumb. */
		togglePathMenu(idx) {
			if (this.pathMenuIdx === idx) { this.pathMenuIdx = null; return; }
			this.pathMenuIdx = idx;
			this.menuRoot = this.pathParts.slice(0, idx).join('/');
			this.menuTreeOpen = {};
			this.menuData = {};
			this.loadMenuDir(this.menuRoot);
		},
		loadMenuDir(dir) {
			axios.get('api/dir-list.json', { params: { dir: dir || '' } })
				.then(({ data }) => {
					const children = (data && data.ok)
						? { dirs: data.dirs || [], files: data.files || [] }
						: { dirs: [], files: [] };
					this.menuData = { ...this.menuData, [dir]: children };
				})
				.catch(() => {
					this.menuData = { ...this.menuData, [dir]: { dirs: [], files: [] } };
				});
		},
		/* Expand/collapse a folder inside the dropdown (VSCode: tree, not list). */
		toggleMenuFolder(path) {
			const open = { ...this.menuTreeOpen };
			if (open[path]) delete open[path];
			else {
				open[path] = true;
				if (!this.menuData[path]) this.loadMenuDir(path);
			}
			this.menuTreeOpen = open;
		},
		pickMenuFile(row) { this.pickPathFile(row.path); },
		pickPathFile(name) {
			if (!this.selected) return;
			const p = name;
			this.pathMenuIdx = null;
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
			const keys = ['activity', 'panelOpen', 'panelHeight', 'panelMaximized', 'sidebarWidth', 'viewAsTree', 'showWhitespace', 'foldsCollapsed', 'stagedOpen', 'changesOpen', 'leftPanePct', 'searchHistory'];
			try {
				const { data } = await axios.get('api/settings.json');
				const s = (data && data.settings) || {};
				for (const k of keys) if (s[k] !== undefined) this[k] = s[k];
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

		/* ---- Ctrl+P quick open (VSCode "Go to File") ---- */
		async openQuickOpen() {
			this.quickOpen = true;
			this.quickQuery = '';
			this.quickIndex = 0;
			this.$nextTick(() => {
				const input = this.$el.querySelector('.quick-open-input');
				if (input) input.focus();
			});
			if (!this.quickFiles.length) await this.loadQuickFiles();
		},
		closeQuickOpen() {
			this.quickOpen = false;
			this.quickQuery = '';
			this.quickIndex = 0;
		},
		async loadQuickFiles() {
			this.quickLoading = true;
			try {
				const { data } = await axios.get('api/files.json');
				if (data && data.ok && Array.isArray(data.files)) this.quickFiles = data.files;
			} catch (e) {
				/* leave empty; the overlay shows "No matching files" */
			} finally {
				this.quickLoading = false;
			}
		},
		onQuickKeydown(e) {
			const n = this.quickRows.length;
			if (e.key === 'ArrowDown') {
				e.preventDefault();
				if (n) this.quickIndex = (this.quickIndex + 1) % n;
				this.scrollQuickIntoView();
			} else if (e.key === 'ArrowUp') {
				e.preventDefault();
				if (n) this.quickIndex = (this.quickIndex - 1 + n) % n;
				this.scrollQuickIntoView();
			} else if (e.key === 'Enter') {
				e.preventDefault();
				const p = this.quickRows[this.quickIndex] || this.quickRows[0];
				if (p) this.pickQuick(p);
			} else if (e.key === 'Escape') {
				e.preventDefault();
				this.closeQuickOpen();
			}
		},
		scrollQuickIntoView() {
			this.$nextTick(() => {
				const el = this.$el.querySelector('.quick-open-item.active');
				if (el && el.scrollIntoView) el.scrollIntoView({ block: 'nearest' });
			});
		},
		pickQuick(p) {
			if (!p) return;
			this.closeQuickOpen();
			this.openFileForEdit({ path: p });
		},
		quickBase(p) {
			const s = String(p || '');
			return s.slice(s.lastIndexOf('/') + 1);
		},
		quickDir(p) {
			const s = String(p || '');
			const i = s.lastIndexOf('/');
			return i >= 0 ? s.slice(0, i) : '';
		},

		onDocClick(e) {
			if (this.pathMenuIdx != null && !e.target.closest('.diff-pathbar')) this.pathMenuIdx = null;
		},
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
			closeSearchEditor() {
				this.searchEditorOpen = false;
			},
			/* Search.vue asks the parent to open its result set in the main editor. */
			openSearchEditorFromChild({ query, results }) {
				this.searchEditorQuery = query;
				this.searchEditorResults = results;
				this.searchEditorOpen = true;
				this.restorePanelForEditor();
			},
			/* Keep the open search-editor tab in sync with a new query run. */
			syncSearchEditor({ query, results }) {
				this.searchEditorQuery = query;
				this.searchEditorResults = results;
			},
			/* Open a search hit as a plain editor and reveal the matched line. */
			async openSearchResult(filePath, line) {
				if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
				this.restorePanelForEditor();
				this.searchEditorOpen = false;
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
				if (next && next.kind === 'plain') this.openPlainTab(next.path);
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
					if (this.quickOpen) this.closeQuickOpen();
					else this.openQuickOpen();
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
					if (this.selected) this.closeFile();
					return;
				}
				if ((e.ctrlKey || e.metaKey) && e.key === 'F4') {
					e.preventDefault();
					if (this.selected) this.closeFile();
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
		document.addEventListener('mousedown', this.onDocClick);
		window.addEventListener('keydown', this.onKeydown);
		// Warn before the browser closes the tab (Ctrl+W) with unsaved edits.
		this._beforeUnload = (e) => {
			if (this.isDirty) { e.preventDefault(); e.returnValue = ''; }
		};
		window.addEventListener('beforeunload', this._beforeUnload);
	},

	unmounted() {
		if (this.pollTimer) clearInterval(this.pollTimer);
		if (this.noticeTimer) clearTimeout(this.noticeTimer);
		if (this.settingsTimer) clearTimeout(this.settingsTimer);
		document.removeEventListener('mousedown', this.onDocClick);
		if (this._beforeUnload) window.removeEventListener('beforeunload', this._beforeUnload);
		window.removeEventListener('keydown', this.onKeydown);
	},
});

const {
	status, selected, diff, diffLoading, stagedOpen, changesOpen,
	commitMessage, notice, expandedFolds, edits, saving,
	viewAsTree, treeOpen, activity, showWhitespace, foldsCollapsed,
	blameTooltip, blameText, totalChanges, hasChanges, viewRows, selectedEntry, selectedDeleted,
	canEditRight, isDirty, stagedTreeRows, changesTreeRows,
	baseName, dirName,
	loadStatus, selectFile, setView, openFileForEdit,
	stageFile, unstageFile, stageAll, unstageAll, discardFile, discardAll, stageBlock, revertBlock, leftPanePct, activeBlockGIdx, onRightFocus, onRightBlur,
	generateMessage, doCommit, syncChanges, syncing, toggleFold,
	onRightInput, saveFile, closeFile, openFile, gotoChange, toggleWhitespace, toggleAllFolds, onKeydown,
	pathParts, pathMenuIdx, menuRows, menuActiveName, togglePathMenu, toggleMenuFolder, pickMenuFile, pickPathFile,
	isPlainFile, editorTabs, tabActive, tabTooltip, activateTab, closeTab,
	rightSelRange,
	plainText, plainCaret, onPlainInput, onEditorCursor,
	cursorLine, cursorCol, fileLanguage, onRightCursor,
	searchFocusPath, searchDetailsOpen, searchHistory,
	searchEditorOpen, searchEditorQuery, searchEditorResults,
	searchOpenPaths, openSearchEditorFromChild, syncSearchEditor,
	closeSearchEditor, openSearchResult,
	toggleViewAsTree, isFolderOpen, toggleFolder, setActivity, clickActivity,
	missingPaths, tabMissing, newUntitledFile, closeAllEditors,
	openCreatedFile, explorerRefreshKey,
	quickOpen, quickQuery, quickFiles, quickIndex, quickLoading, quickRows,
	openQuickOpen, closeQuickOpen, onQuickKeydown, pickQuick, quickBase, quickDir,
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
.codicon-add::before { content: "\ea60"; }
.codicon-trash::before { content: "\ea81"; }
.codicon-close::before { content: "\ea76"; }
.codicon-close-all::before { content: "\eac1"; }
.codicon-save-all::before { content: "\eb49"; }
.codicon-screen-full::before { content: "\eb4c"; }
.codicon-screen-normal::before { content: "\eb4d"; }
.codicon-lock::before { content: "\ea75"; }
.codicon-refresh::before { content: "\eb37"; }
.codicon-clear-all::before { content: "\eabf"; }
.codicon-new-file::before { content: "\ea7f"; }
.codicon-list-tree::before { content: "\eb86"; }
.codicon-list-flat::before { content: "\eb84"; }
.codicon-case-sensitive::before { content: "\eab1"; }
.codicon-whole-word::before { content: "\eb7e"; }
.codicon-regex::before { content: "\eb38"; }
.codicon-collapse-all::before { content: "\eac5"; }
.codicon-chevron-right::before { content: "\eab6"; }
.codicon-chevron-down::before { content: "\eab4"; }
.codicon-edit::before { content: "\ea73"; }
.codicon-open-preview::before { content: "\eb28"; }
.codicon-settings-gear::before { content: "\eb51"; }
.codicon-ellipsis::before { content: "\ea7c"; }
.codicon-preserve-case::before { content: "\eb2e"; }
.codicon-replace-all::before { content: "\eb3c"; }
/* ---------- welcome / default page moved to Welcome.vue ---------- */
.sidebar-empty { padding: 12px 16px; color: #8a8a8a; }

.sr-count {
  flex-shrink: 0; margin-left: auto;
  min-width: 16px; height: 16px; padding: 0 4px;
  border-radius: 8px; background: #4d4d4d; color: #ffffff;
  font-size: 11px; line-height: 16px; text-align: center;
}
.sr-line { flex-shrink: 0; min-width: 28px; text-align: right; color: #858585; }
.sr-text { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; }

/* ---------- Search editor tab ---------- */
.search-editor { flex: 1; min-height: 0; display: flex; flex-direction: column; background: #1e1e1e; }
.se-tabbar { display: flex; align-items: center; height: 35px; flex-shrink: 0; background: #252526; border-bottom: 1px solid #1e1e1e; }
.se-tab { display: flex; align-items: center; gap: 6px; height: 100%; padding: 0 10px; background: #1e1e1e; border-right: 1px solid #252526; color: #cccccc; }
.se-tab-icon { font-size: 14px; }
.se-tab-name { max-width: 320px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.se-body { flex: 1; min-height: 0; overflow: auto; padding: 8px 0; }
.se-summary { padding: 4px 16px 8px; color: #858585; font-size: 12px; }
.se-file { margin-bottom: 6px; }
.se-file-head { display: flex; align-items: center; gap: 8px; padding: 2px 16px; color: #cccccc; font-size: 12px; font-weight: 600; }
.se-file-name { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.se-match {
  display: flex; gap: 10px; padding: 1px 16px 1px 28px;
  font-family: Menlo, Consolas, monospace; font-size: 12px; color: #cccccc;
  cursor: pointer; white-space: nowrap;
}
.se-match:hover { background: #2a2d2e; }
.activity-bar .ab-icon { cursor: pointer; }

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
.git-body { display: flex; flex: 1; min-height: 0; }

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
.empty { margin: auto; text-align: center; color: #858585; padding: 60px 20px; }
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
/* Tab strip: tabs keep their full width and never wrap. The strip scrolls
   horizontally (scrollbar hidden); the active tab is scrolled into view so a
   newly opened file is always visible, while older tabs move out of view. */
.tabs-strip {
  display: flex;
  align-items: center;
  flex: 1 1 auto;
  min-width: 0;
  overflow-x: auto;
  overflow-y: hidden;
  scrollbar-width: none;
}
.tabs-strip::-webkit-scrollbar { display: none; }
.tab-side {
  display: flex;
  align-items: center;
  gap: 6px;
  padding: 0 14px;
  height: 35px;
  line-height: 35px;
  background: #252526;
  cursor: pointer;
  border-right: 1px solid #1e1e1e;
  flex: 0 0 auto;
  max-width: 240px;
  overflow: hidden;
}
.tab-side.active { background: #1e1e1e; }
.tab-icon { width: 14px; height: 14px; flex: none; color: #c5c5c5; }
.tab-name { color: #e0e0e0; font-size: 13px; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; min-width: 0; flex: 0 1 auto; }
.tab-name.deleted {
  color: #f48771;
  text-decoration: line-through;
  text-decoration-color: #f48771;
}
.tab-name.preview { font-style: italic; }
.tab-deleted { color: #f48771; font-size: 11px; }
/* read-only indicator for staged (Index) files, VSCode uses codicon "lock" */
.tab-lock { font-size: 13px; color: #858585; line-height: 1; }
.tab-side:hover .tab-lock { color: #cccccc; }
.tab-side-label { color: #858585; font-size: 11px; }
.pathbar-deleted { color: #f48771; }
/* unsaved-edits indicator (VSCode: a white dot on the editor tab) */
.dirty-dot {
  display: inline-block;
  width: 8px;
  height: 8px;
  background: #ffffff;
  border-radius: 50%;
  margin-left: 6px;
  vertical-align: middle;
}
/* VSCode: a dirty tab shows the dot in place of the close ×; hovering restores ×. */
.tab-side.dirty .tab-close { display: none; }
.tab-side.dirty:hover .tab-close { display: inline-flex; }
.tab-side.dirty:hover .dirty-dot { display: none; }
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
.tab-close {
  margin-left: 6px;
  align-self: center;
  width: 22px;
  height: 22px;
  display: inline-flex;
  align-items: center;
  justify-content: center;
  border: none;
  background: transparent;
  color: #cccccc;
  font-size: 15px;
  line-height: 1;
  border-radius: 4px;
  cursor: pointer;
}
.tab-close:hover { background: #4a4a4a; color: #fff; }
/* diff editor toolbar (top-right), VSCode-style icon buttons */
.diff-toolbar { margin-left: auto; display: flex; align-items: center; gap: 2px; padding: 0 8px 0 10px; flex: none; }
.tb-btn {
  display: inline-flex;
  align-items: center;
  justify-content: center;
  width: 24px;
  height: 22px;
  padding: 0;
  border: none;
  background: transparent;
  color: #cccccc;
  border-radius: 4px;
  cursor: pointer;
}
.tb-btn:hover { background: #4a4a4a; color: #fff; }
.tb-btn.active { color: #fff; background: rgba(255, 255, 255, 0.12); }

.diff-pathbar {
  position: relative;
  display: flex;
  align-items: center;
  gap: 4px;
  padding: 4px 16px;
  background: #1e1e1e;
  border-bottom: 1px solid #252526;
  color: #858585;
  font-size: 11px;
  font-family: monospace;
  flex-shrink: 0;
}
.pb-sep { color: #6e6e6e; }
.pb-dir { color: #858585; }
.pb-file-wrap { position: relative; display: inline-flex; }
.pb-file {
  display: inline-flex; align-items: center; gap: 3px;
  margin: 0; padding: 1px 4px; background: transparent; border: none;
  color: #cccccc; font: inherit; cursor: pointer; border-radius: 2px;
}
.pb-file:hover { background: #2a2d2e; color: #ffffff; }
.pb-file.deleted {
  color: #f48771;
  text-decoration: line-through;
  text-decoration-color: #f48771;
}
.pb-caret { font-size: 9px; color: #858585; }
.path-menu {
  position: absolute; top: 100%; left: 0; margin-top: 2px; z-index: 60;
  width: 260px; max-width: calc(100vw - 40px); max-height: 320px;
  overflow-y: auto; overflow-x: hidden;
  background: #252526; border: 1px solid #454545;
  box-shadow: 0 2px 8px rgba(0, 0, 0, 0.45); padding: 4px 0;
  font-family: monospace; font-size: 12px;
}
.path-menu-item {
  padding: 4px 12px; color: #cccccc; cursor: pointer; white-space: nowrap;
  overflow: hidden; text-overflow: ellipsis;
}
.pm-chevron {
  color: #858585; margin-right: 4px; font-size: 11px;
  display: inline-block; width: 10px; text-align: center;
  transition: transform 0.12s ease;
}
.pm-chevron.open { transform: rotate(90deg); }
.path-menu-item:hover { background: #04395e; color: #ffffff; }
.path-menu-item.active { background: #094771; color: #ffffff; }
.path-menu-empty { padding: 4px 12px; color: #858585; }

/* ---------- status bar ---------- */
.status-bar {
  height: 22px;
  background: var(--bg-statusbar);
  color: #cccccc;
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0 8px;
  font-size: 12px;
  flex-shrink: 0;
}
.sb-left, .sb-right { display: flex; align-items: center; gap: 4px; }
.sb-item { padding: 0 4px; cursor: default; white-space: nowrap; }
.sb-item:hover { background: rgba(255,255,255,0.12); }
.sb-branch, .sb-sync { display: inline-flex; align-items: center; gap: 4px; }
.sb-blame { display: inline-flex; align-items: center; gap: 4px; }
.sb-blame-icon { flex-shrink: 0; opacity: 0.9; }
.sb-branch { font-weight: 600; }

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
/* .t-dot elements are created imperatively in JS and therefore carry no SFC
   scope attribute; their size/colour are set inline by TerminalPanel._styleTermDot(). */
/* Left-gutter command decorations, matching real VSCode's terminal:
   a BLUE filled dot marks an already-executed command; a GRAY (non-blue)
   outline circle marks the current prompt line ready to execute. Output
   lines reserve the same gutter (padding-left) so command + output text
   stay aligned. */
.term-line { position: relative; white-space: pre-wrap; word-break: break-word; padding-left: 18px; }
.term-line.cmd::before {
	content: '';
	position: absolute;
	left: 4px;
	top: 50%;
	transform: translateY(-50%);
	width: 8px;
	height: 8px;
	border-radius: 50%;
	background: #3fc6ff;
}
.term-input-row { position: relative; display: flex; align-items: center; gap: 6px; padding-left: 18px; }
.term-input-row::before {
	content: '';
	position: absolute;
	left: 4px;
	top: 50%;
	transform: translateY(-50%);
	width: 8px;
	height: 8px;
	border-radius: 50%;
	border: 2px solid #cccccc;
	background: transparent;
}
.term-prompt { white-space: nowrap; }
/* VSCode maps the bashrc bold color codes to bright ANSI colors (not bold weight). */
.pp-user { color: #23d18b; }  /* terminal.ansiBrightGreen — 01;32 (user@host) */
.pp-dir  { color: #3b8eea; }  /* terminal.ansiBrightBlue  — 01;34 (cwd)        */
.pp-sep  { color: #cccccc; }  /* : and $ use the default foreground          */
.term-input {
  flex: 1;
  min-width: 0;
  padding: 0;
  background: transparent;
  border: none;
  outline: none;
  color: #cccccc;
  font: inherit;
  caret-color: #aeafad;
}

/* Ctrl+P quick open — VSCode-style dropdown anchored near the top. */
.quick-open-backdrop {
  position: fixed;
  inset: 0;
  z-index: 3000;
  background: rgba(0, 0, 0, 0.18);
}
.quick-open {
  position: absolute;
  top: 4px;
  left: 50%;
  transform: translateX(-50%);
  width: 600px;
  max-width: calc(100vw - 40px);
  display: flex;
  flex-direction: column;
  background: #252526;
  border: 1px solid #454545;
  border-radius: 5px;
  box-shadow: 0 6px 24px rgba(0, 0, 0, 0.5);
  overflow: hidden;
}
.quick-open-field {
  display: flex;
  align-items: center;
  padding: 6px 10px;
  border-bottom: 1px solid #454545;
  background: #252526;
}
.quick-open-input {
  flex: 1;
  min-width: 0;
  height: 24px;
  padding: 0 4px;
  background: #3c3c3c;
  border: 1px solid #3c3c3c;
  border-radius: 2px;
  outline: none;
  color: #cccccc;
  font: 13px/24px -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
}
.quick-open-input:focus { border-color: #007fd4; }
.quick-open-input::placeholder { color: #8b8b8b; }
.quick-open-list {
  max-height: 440px;
  overflow-y: auto;
  padding: 4px 0;
}
.quick-open-item {
  display: flex;
  align-items: center;
  gap: 6px;
  height: 22px;
  padding: 0 10px;
  cursor: pointer;
  color: #cccccc;
  font: 13px/22px -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
  white-space: nowrap;
  overflow: hidden;
}
.quick-open-item.active { background: #04395e; color: #ffffff; }
.qo-icon { flex-shrink: 0; font-size: 16px; color: #c5c5c5; }
.quick-open-item.active .qo-icon { color: #ffffff; }
.qo-name { flex-shrink: 0; }
.qo-dir { color: #8b8b8b; font-size: 12px; overflow: hidden; text-overflow: ellipsis; }
.quick-open-item.active .qo-dir { color: #c8d9ea; }
.quick-open-empty {
  padding: 8px 12px;
  color: #8b8b8b;
  font: 13px/18px -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
}
</style>
