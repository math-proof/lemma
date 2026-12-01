<template>
  <div class="git-app">
    <div class="git-body">
      <!-- VSCode activity bar -->
      <div class="activity-bar">
        <div class="ab-icon" :class="{ active: activity === 'explorer' }" title="Explorer (Ctrl+Shift+E)" @click="setActivity('explorer')">
          <svg viewBox="0 0 16 16" width="24" height="24" fill="currentColor" aria-hidden="true">
            <path d="M9.5 1H3.5C2.67 1 2 1.67 2 2.5v10C2 13.33 2.67 14 3.5 14h6c.83 0 1.5-.67 1.5-1.5V5.67L10.33 3 9.5 1z" opacity=".4"/>
            <path d="M12.5 3H7.5C6.67 3 6 3.67 6 4.5v8c0 .83.67 1.5 1.5 1.5h5c.83 0 1.5-.67 1.5-1.5v-8C14 3.67 13.33 3 12.5 3z"/>
          </svg>
        </div>
        <div class="ab-icon" :class="{ active: activity === 'search' }" title="Search (Ctrl+Shift+F)" @click="setActivity('search')">
          <svg viewBox="0 0 16 16" width="24" height="24" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
            <circle cx="7" cy="7" r="4.2"/>
            <line x1="10.2" y1="10.2" x2="14" y2="14"/>
          </svg>
        </div>
        <div class="ab-icon" :class="{ active: activity === 'scm' }" title="Source Control (Ctrl+Shift+G)" @click="setActivity('scm')">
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
      <aside class="sidebar" v-if="activity === 'scm'">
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
              v-model="commitMessage" rows="1"
              :placeholder="commitPlaceholder"
              @keydown.ctrl.enter.prevent="doCommit()"
              @keydown.meta.enter.prevent="doCommit()"
            ></textarea>
            <button class="gen-msg-btn" title="Generate Commit Message" @click="generateMessage">✦</button>
          </div>
          <div v-if="status.ahead > 0 && !hasChanges" class="commit-row" :class="{ 'row-disabled': syncing }">
            <button class="commit-btn sync-btn" :disabled="syncing" @click="syncChanges()">
              <svg viewBox="0 0 16 16" width="13" height="13" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                <path d="M2.5 8a5.5 5.5 0 0 1 9.4-3.9L14 6"/><path d="M14 2.5V6h-3.5"/>
                <path d="M13.5 8a5.5 5.5 0 0 1-9.4 3.9L2 10"/><path d="M2 13.5V10h3.5"/>
              </svg>
              Sync Changes {{ status.ahead }} <span class="sync-arrow">↑</span>
            </button>
          </div>
          <div v-else class="commit-row" :class="{ 'row-disabled': !hasChanges }">
            <button class="commit-btn" :disabled="!hasChanges" @click="doCommit()">✓ Commit</button>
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

      <!-- Explorer / Search placeholder sidebars -->
      <aside v-else-if="activity === 'explorer' || activity === 'search'" class="sidebar">
        <div class="scm-header">
          <div class="scm-title"><span class="scm-name">{{ activity === 'explorer' ? 'EXPLORER' : 'SEARCH' }}</span></div>
        </div>
        <div class="sidebar-empty">Nothing to show yet.</div>
      </aside>

      <!-- editor / diff area -->
      <main class="main">
        <div v-if="!selected" class="welcome">
          <svg class="welcome-logo" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true">
            <path d="M23.15 2.587 18.21.21a1.494 1.494 0 0 0-1.705.29l-9.46 8.63-4.12-3.128a.999.999 0 0 0-1.276.057L.327 7.261A1 1 0 0 0 .326 8.74L3.899 12 .326 15.26a1 1 0 0 0 .001 1.479L1.65 17.94a.999.999 0 0 0 1.276.057l4.12-3.128 9.46 8.63a1.492 1.492 0 0 0 1.704.29l4.942-2.377A1.5 1.5 0 0 0 24 20.06V3.939a1.5 1.5 0 0 0-.85-1.352zm-5.146 14.861L10.826 12l7.178-5.448v10.896z"/>
          </svg>
          <div class="welcome-list">
            <button class="welcome-item" @click="setActivity('explorer')">
              <span class="wi-icon">
                <svg viewBox="0 0 16 16" width="16" height="16" fill="currentColor" aria-hidden="true">
                  <path d="M9.5 1H3.5C2.67 1 2 1.67 2 2.5v10C2 13.33 2.67 14 3.5 14h6c.83 0 1.5-.67 1.5-1.5V5.67L10.33 3 9.5 1z" opacity=".4"/>
                  <path d="M12.5 3H7.5C6.67 3 6 3.67 6 4.5v8c0 .83.67 1.5 1.5 1.5h5c.83 0 1.5-.67 1.5-1.5v-8C14 3.67 13.33 3 12.5 3z"/>
                </svg>
              </span>
              <span class="wi-label">Explorer</span>
              <span class="wi-keys"><kbd>Ctrl</kbd><i>+</i><kbd>Shift</kbd><i>+</i><kbd>E</kbd></span>
            </button>
            <button class="welcome-item" @click="setActivity('search')">
              <span class="wi-icon">
                <svg viewBox="0 0 16 16" width="16" height="16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                  <circle cx="7" cy="7" r="4.2"/>
                  <line x1="10.2" y1="10.2" x2="14" y2="14"/>
                </svg>
              </span>
              <span class="wi-label">Search</span>
              <span class="wi-keys"><kbd>Ctrl</kbd><i>+</i><kbd>Shift</kbd><i>+</i><kbd>F</kbd></span>
            </button>
            <button class="welcome-item" @click="setActivity('scm')">
              <span class="wi-icon">
                <svg viewBox="0 0 16 16" width="16" height="16" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                  <circle cx="4" cy="3.2" r="1.5"/>
                  <circle cx="4" cy="12.8" r="1.5"/>
                  <circle cx="12.5" cy="8" r="1.5"/>
                  <path d="M4 4.7v6.6M5.3 4c2 .5 3.2 1.9 3.2 4s-1.2 3.5-3.2 4"/>
                </svg>
              </span>
              <span class="wi-label">Source Control</span>
              <span class="wi-keys"><kbd>Ctrl</kbd><i>+</i><kbd>Shift</kbd><i>+</i><kbd>G</kbd></span>
            </button>
          </div>
        </div>
        <template v-else>
          <div class="diff-tabs">
            <div class="tab-side" :class="{ dirty: isDirty }">
              <svg class="tab-icon" viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M9 1.5H4.5c-.55 0-1 .45-1 1v11c0 .55.45 1 1 1h7c.55 0 1-.45 1-1V5z"/><path d="M9 1.5V5h3.5"/></svg>
              <span class="tab-name" :class="{ deleted: selectedDeleted, unmodified: !isDirty }">{{ baseName(selected.path) }}<template v-if="!isPlainFile"> {{ selected.staged ? '(Index)' : '(Working Tree)' }}</template></span>
              <span v-if="isDirty" class="dirty-dot" title="Unsaved changes — Ctrl+S to save"></span>
              <span v-if="selectedDeleted" class="tab-deleted">(Deleted)</span>
              <button class="tab-close" title="Close (Ctrl+F4)" @click="closeFile()">×</button>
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
                <button class="pb-file" :title="selected.path" @click.stop="togglePathMenu(idx)">{{ seg }}<span v-if="idx === pathParts.length - 1" class="pb-caret">⌄</span></button>
                <div v-if="pathMenuIdx === idx" class="path-menu" @click.stop>
                  <div v-for="d in dirDirs" :key="'d:' + d" class="path-menu-item path-menu-dir"
                       :class="{ active: d === menuActiveName }" @click="enterMenuDir(d)">
                    <span class="pm-chevron">›</span>{{ d }}
                  </div>
                  <div v-for="f in dirFiles" :key="'f:' + f" class="path-menu-item"
                       :class="{ active: f === menuActiveName }" @click="pickPathFile(f)">{{ f }}</div>
                  <div v-if="!dirDirs.length && !dirFiles.length" class="path-menu-empty">No entries</div>
                </div>
              </span>
            </template>
            <span v-if="selectedDeleted" class="pathbar-deleted"> (Deleted)</span>
          </div>

          <!-- file with no git changes: plain single editor (editable) -->
          <div v-if="isPlainFile" class="plain-editor">
            <div class="plain-gutter">
              <div v-for="n in plainLineCount" :key="n">{{ n }}</div>
            </div>
            <textarea class="plain-code" :value="plainText" wrap="off" spellcheck="false"
                      @input="onPlainInput" @scroll="onPlainScroll"
                      @click="onPlainCursor" @keyup="onPlainCursor"></textarea>
          </div>
          <div v-else-if="diffLoading" class="empty">loading…</div>
          <div v-else-if="diff && diff.binary" class="empty">Binary file — diff not shown.</div>
          <div v-else-if="!diff || !diff.rows || !diff.rows.length" class="empty">
            No {{ selected.staged ? 'staged' : 'working tree' }} changes in this file.
          </div>
          <div v-else class="d2h-split" ref="diffSplit">
            <!-- left comparison side (HEAD / Index) -->
            <div class="d2h-pane left" :style="{ flexGrow: leftPanePct }" @scroll="onPaneScroll($event)">
              <table class="d2h" cellspacing="0" cellpadding="0">
              <colgroup>
                <col class="col-old-ln"><col class="col-old"><col class="col-act">
              </colgroup>
              <tbody>
                <template v-for="(item, i) in viewRows">
                  <tr v-if="item.type === 'row'" :key="'l' + i" :class="'row-' + item.row.kind">
                    <td class="ln old" :class="{ empty: !item.row.left }">{{ item.row.left ? item.row.left.no : '' }}</td>
                    <td class="code old" :class="[item.row.kind, { empty: !item.row.left }]">{{ item.row.left ? item.row.left.text : '' }}</td>
                    <td class="act-cell" :class="{ 'has-actions': isBlockStart(i) && item.gIdx === activeBlockGIdx }">
                      <div v-if="isBlockStart(i) && item.gIdx === activeBlockGIdx" class="blk-actions"
                           :style="{ top: (50 + (blockLen(i) - 1) * 50) + '%' }">
                        <button class="blk-btn" title="Revert Block" @mousedown.prevent @click.stop="revertBlock()">
                          <svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 8h9"/><path d="M9 5l3 3-3 3"/></svg>
                        </button>
                        <button class="blk-btn" title="Stage Block" @mousedown.prevent @click.stop="stageBlock()">
                          <svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" aria-hidden="true"><path d="M8 3v10"/><path d="M3 8h10"/></svg>
                        </button>
                      </div>
                    </td>
                  </tr>
                  <tr v-else :key="'lf' + i" class="row-fold"
                      :title="item.expanded ? 'Double click to collapse' : 'Double click to unfold'"
                      @dblclick="toggleFold(item.key)">
                    <td colspan="3" class="fold-cell">
                      <button class="fold-toggle"
                              :title="item.expanded ? 'Fold Unchanged Region' : 'Show Unchanged Region'"
                              @click.stop="toggleFold(item.key)">
                        <svg v-if="item.expanded" viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                          <path d="M4 3.2l4 4 4-4"/><path d="M4 12.8l4-4 4 4"/>
                        </svg>
                        <svg v-else viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                          <path d="M4 6.2l4-4 4 4"/><path d="M4 9.8l4 4 4-4"/>
                        </svg>
                      </button>
                      <span class="fold-label">{{ item.expanded ? (item.count + ' lines') : (item.count + ' hidden lines') }}</span>
                    </td>
                  </tr>
                </template>
              </tbody>
              </table>
            </div>

            <!-- draggable splitter between the two comparison views -->
            <div class="d2h-splitter" :class="{ resizing }" @mousedown="startResize"></div>

            <!-- right comparison side (Working Tree) -->
            <div class="d2h-pane right" :style="{ flexGrow: 100 - leftPanePct }" @scroll="onPaneScroll($event)">
              <table class="d2h" cellspacing="0" cellpadding="0">
              <colgroup>
                <col class="col-new-ln"><col class="col-new">
              </colgroup>
              <tbody>
                <template v-for="(item, i) in viewRows">
                  <tr v-if="item.type === 'row'" :key="'r' + i" :class="'row-' + item.row.kind">
                    <td class="ln new" :class="{ empty: !item.row.right }">{{ item.row.right ? item.row.right.no : '' }}</td>
                    <td class="code new" :class="[item.row.kind, { empty: !item.row.right }]"
                        :contenteditable="canEditRight && !!item.row.right"
                        :data-row-idx="item.gIdx"
                        spellcheck="false"
                        @focus="onRightFocus(item)"
                        @blur="onRightBlur()"
                        @click="onRightCursor(item)"
                        @keyup="onRightCursor(item)"
                        @input="onRightInput(item, $event)">{{ item.row.right ? item.row.right.text : '' }}</td>
                  </tr>
                  <tr v-else :key="'rf' + i" class="row-fold"
                      :title="item.expanded ? 'Double click to collapse' : 'Double click to unfold'"
                      @dblclick="toggleFold(item.key)">
                    <td colspan="2" class="fold-cell">
                      <button class="fold-toggle"
                              :title="item.expanded ? 'Fold Unchanged Region' : 'Show Unchanged Region'"
                              @click.stop="toggleFold(item.key)">
                        <svg v-if="item.expanded" viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                          <path d="M4 3.2l4 4 4-4"/><path d="M4 12.8l4-4 4 4"/>
                        </svg>
                        <svg v-else viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                          <path d="M4 6.2l4-4 4 4"/><path d="M4 9.8l4 4 4-4"/>
                        </svg>
                      </button>
                      <span class="fold-label">{{ item.expanded ? (item.count + ' lines') : (item.count + ' hidden lines') }}</span>
                    </td>
                  </tr>
                </template>
              </tbody>
              </table>
            </div>
          </div>
        </template>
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
      <div class="sb-right">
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
				activity: 'scm', // 'welcome' | 'explorer' | 'search' | 'scm'  (Source Control shown by default)
				showWhitespace: false,
				changeIdx: -1,
				leftPanePct: 50,   // left pane width share, changed by dragging the splitter
				resizing: false,
				syncing: false,        // a "Sync Changes" push is in flight (button dims)
				activeBlockGIdx: null, // gIdx of the change block whose actions are shown (focused line)
				pathMenuIdx: null,     // breadcrumb segment whose dropdown is open
				menuDir: null,         // folder currently listed in that dropdown
				dirFiles: [],          // files in menuDir
				dirDirs: [],           // subfolders in menuDir
				plainText: '',         // single-editor content (file with no git changes)
				plainOriginal: '',     // content as loaded/saved (dirty check)
				cursorLine: 1,         // status bar Ln/Col of the focused editor
				cursorCol: 1,
				blame: {},             // per-line blame: { [lineNo]: { author, time, summary } }
				pinnedPath: null,      // breadcrumb-picked file (may have no git changes)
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
			return this.menuDir === parent ? this.pathParts[this.pathMenuIdx] : null;
		},
		totalChanges() {
			return this.status.staged.length + this.status.changes.length;
		},
		commitPlaceholder() {
			return `Message (Ctrl+Enter to commit on "${this.status.branch || 'branch'}")`;
		},
		/* Any local changes left to commit? (staged + working tree) */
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
		/* Status bar language id, derived from the open file's extension. */
		fileLanguage() {
			const p = (this.selected && this.selected.path) || '';
			const ext = p.slice(p.lastIndexOf('.') + 1).toLowerCase();
			const map = {
				vue: 'vue', js: 'JavaScript', mjs: 'JavaScript', cjs: 'JavaScript',
				jsx: 'JavaScript', ts: 'TypeScript', tsx: 'TypeScript', json: 'JSON',
				css: 'CSS', scss: 'SCSS', html: 'HTML', md: 'Markdown',
				py: 'Python', sh: 'Shell Script', yml: 'YAML', yaml: 'YAML', sql: 'SQL',
			};
			return map[ext] || 'Plain Text';
		},
		plainLineCount() {
			return (this.plainText || '').split('\n').length;
		},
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
		/* Tooltip for the trailing status letter, e.g. "~/github/lean/server/vscode.mjs•modified". */
		statusTitle(f) {
			if (!f) return '';
			const root = (this.status && this.status.root) || '';
			const home = root ? root.replace(/^\/(?:home|Users)\/[^/]+/, '~') : '';
			const abs = home ? `${home}/${f.path}` : f.path;
			return `${abs}•${f.label || 'modified'}`;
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
					// A file picked from the breadcrumb may have no pending changes; keep it.
					if (!stillThere && !(sel && sel.path === this.pinnedPath)) {
						const first = data.changes[0] || data.staged[0];
						if (first) { this.selected = { path: first.path, staged: !!first.staged }; this.loadDiff(); }
						else { this.selected = null; this.diff = null; }
					}
				}
			} catch (e) { /* keep previous status; transient */ }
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
			this.loadBlame();
			if (this.selected.plain) {
				// No git changes → plain single-editor view: load the worktree file.
				this.diff = null;
				this.plainText = '';
				this.plainOriginal = '';
				try {
					const { data } = await axios.get('api/git/file.json', { params: { path: this.selected.path } });
					if (data && data.ok) {
						this.plainText = data.content;
						this.plainOriginal = data.content;
					}
				} catch (e) {
					this.plainText = '';
					this.plainOriginal = '';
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
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.pinnedPath = null;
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
			this.pinnedPath = f.path;
			this.selected = { path: f.path, staged: false, plain: true };
			this.loadDiff();
		},

		/* Breadcrumb dropdowns: each segment lists its sibling entries (folders +
		   files) in the segment's parent folder — like VSCode's breadcrumb. */
		togglePathMenu(idx) {
			if (this.pathMenuIdx === idx) { this.pathMenuIdx = null; return; }
			this.pathMenuIdx = idx;
			this.menuDir = this.pathParts.slice(0, idx).join('/');
			this.loadMenuDir();
		},
		loadMenuDir() {
			this.dirFiles = [];
			this.dirDirs = [];
			axios.get('api/dir-list.json', { params: { dir: this.menuDir || '' } })
				.then(({ data }) => {
					if (data && data.ok) {
						this.dirFiles = data.files || [];
						this.dirDirs = data.dirs || [];
					}
				})
				.catch(() => {});
		},
		enterMenuDir(name) {
			this.menuDir = this.menuDir ? `${this.menuDir}/${name}` : name;
			this.loadMenuDir();
		},
		pickPathFile(name) {
			if (!this.selected) return;
			const p = this.menuDir ? `${this.menuDir}/${name}` : name;
			this.pathMenuIdx = null;
			if (p === this.selected.path) return;
			if (this.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.pinnedPath = p;
			// No git changes for this file → open it as a plain editable editor.
			const inStaged = this.status.staged.some((f) => f.path === p);
			const inChanges = this.status.changes.some((f) => f.path === p);
			const plain = !inStaged && !inChanges;
			this.selected = { path: p, staged: plain ? false : (inStaged && !inChanges), plain };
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

		/* First row of a contiguous change block (add/del/mod) — shows the block actions. */
		isBlockStart(i) {
			const items = this.viewRows || [];
			const it = items[i];
			if (!it || it.type !== 'row' || it.row.kind === 'context') return false;
			const prev = items[i - 1];
			return !prev || prev.type !== 'row' || prev.row.kind === 'context';
		},
		/* Number of rows in the change block starting at view index i. Folds never
		   split a block, so contiguous non-context rows are the whole block. */
		blockLen(i) {
			const items = this.viewRows || [];
			let n = 0;
			for (let j = i; j < items.length; j++) {
				const it = items[j];
				if (it.type !== 'row' || it.row.kind === 'context') break;
				n++;
			}
			return n;
		},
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
		/* Drag the splitter between the two comparison views to change their widths. */
		startResize(e) {
			e.preventDefault();
			this.resizing = true;
			// `this.$refs` is not populated by this wrapper; use the root element
			// (same pattern as the other methods) and query the split container.
			const splitEl = this.$el && this.$el.querySelector('.d2h-split');
			const move = (ev) => {
				if (!splitEl) return;
				const r = splitEl.getBoundingClientRect();
				let pct = ((ev.clientX - r.left) / r.width) * 100;
				pct = Math.max(20, Math.min(80, pct));
				this.leftPanePct = pct;
			};
			const up = () => {
				this.resizing = false;
				window.removeEventListener('mousemove', move);
				window.removeEventListener('mouseup', up);
			};
			window.addEventListener('mousemove', move);
			window.addEventListener('mouseup', up);
		},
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
			if (this.pathMenuIdx != null && !e.target.closest('.diff-pathbar')) this.pathMenuIdx = null;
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
				this.edits = {};
				this.showNotice(`Saved ${this.baseName(this.selected.path)}`, 'ok');
				await this.afterMutation();
			} catch (e) {
				this.showNotice(`save failed: ${String(e?.message || e)}`, 'err');
			} finally {
				this.saving = false;
			}
		},
		onPlainInput(e) {
			this.plainText = e.target.value;
		},
		onPlainScroll(e) {
			const g = this.$el && this.$el.querySelector('.plain-gutter');
			if (g) g.scrollTop = e.target.scrollTop;
		},
		onPlainCursor(e) {
			const el = e.target;
			const pos = el.selectionStart || 0;
			const upto = el.value.slice(0, pos);
			const nl = upto.lastIndexOf('\n');
			this.cursorLine = upto.split('\n').length;
			this.cursorCol = pos - nl;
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
		/* Human-readable age for a commit time (epoch seconds). */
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
			closeFile() {
				this.selected = null;
				this.diff = null;
				this.diffLoading = false;
				this.edits = {};
				this.expandedFolds = {};
			},
			onPaneScroll(e) {
				const el = e.target;
				const panes = el.parentElement ? el.parentElement.querySelectorAll('.d2h-pane') : [];
				const other = panes[0] === el ? panes[1] : (panes[1] === el ? panes[0] : null);
				// keep the two sides vertically in step; horizontal scroll stays independent
				if (other && Math.abs(other.scrollTop - el.scrollTop) > 0.5) other.scrollTop = el.scrollTop;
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
			if ((e.ctrlKey || e.metaKey) && e.shiftKey) {
					const k = e.key.toLowerCase();
					if (k === 'e') { e.preventDefault(); this.setActivity('explorer'); return; }
					if (k === 'f') { e.preventDefault(); this.setActivity('search'); return; }
					if (k === 'g') { e.preventDefault(); this.setActivity('scm'); return; }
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
			// copy the absolute OS path.
			if (e.altKey && e.shiftKey && (e.key === 'c' || e.key === 'C')) {
				const el = document.activeElement;
				const inDiffCell = el && el.matches && el.matches('td.code.new[contenteditable="true"]');
				const inPlain = !!(el && el.closest && el.closest('.plain-editor'));
				if (inDiffCell || inPlain) {
					e.preventDefault();
					this.copyPathToClipboard();
					return;
				}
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
		/* VSCode "Copy Path of Active File": absolute OS path of the open file. */
		copyPathToClipboard() {
			if (!this.selected) return;
			const root = this.status && this.status.root;
			if (!root) return;
			const abs = root.replace(/[\\/]+$/, '') + '/' + this.selected.path;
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
	viewAsTree, treeOpen, activity, showWhitespace, foldsCollapsed,
	blameTooltip, blameText, totalChanges, commitPlaceholder, hasChanges, viewRows, selectedEntry, selectedDeleted,
	canEditRight, isDirty, stagedTreeRows, changesTreeRows,
	statusGlyph, statusClass, statusTitle, baseName, dirName, isSelected,
	loadStatus, selectFile, setView, openFileForEdit,
	stageFile, unstageFile, stageAll, unstageAll, discardFile, discardAll, isBlockStart, blockLen, stageBlock, revertBlock, leftPanePct, resizing, startResize, activeBlockGIdx, onRightFocus, onRightBlur,
	generateMessage, doCommit, syncChanges, syncing, toggleFold,
	onRightInput, saveFile, reapplyEdits, closeFile, onPaneScroll, openFile, gotoChange, toggleWhitespace, toggleAllFolds, onKeydown,
	pathParts, pathMenuIdx, dirFiles, dirDirs, menuActiveName, togglePathMenu, enterMenuDir, pickPathFile,
	isPlainFile, plainText, plainLineCount, onPlainInput, onPlainScroll, onPlainCursor,
	cursorLine, cursorCol, fileLanguage, onRightCursor,
	toggleViewAsTree, isFolderOpen, toggleFolder, setActivity,
} = self.globals;
</script>

<style scoped>
/* ---------- welcome / default page ---------- */
.welcome {
  position: relative;
  height: 100%;
  display: flex;
  align-items: center;
  justify-content: center;
  overflow: hidden;
}
.welcome-logo {
  position: absolute;
  top: 44%;
  left: 50%;
  width: min(46vh, 340px);
  height: auto;
  transform: translate(-50%, -50%);
  color: #232323;
  pointer-events: none;
}
.welcome-list {
  position: relative;
  z-index: 1;
  display: flex;
  flex-direction: column;
  gap: 2px;
  width: 300px;
  margin-top: 22vh;
}
.welcome-item {
  display: flex;
  align-items: center;
  gap: 10px;
  width: 100%;
  padding: 5px 8px;
  background: none;
  border: none;
  border-radius: 4px;
  color: #cccccc;
  font: inherit;
  text-align: left;
  cursor: pointer;
}
.welcome-item:hover { background: #2a2d2e; }
.wi-icon { display: inline-flex; color: #9d9d9d; }
.wi-label { flex: 1; }
.wi-keys { display: inline-flex; align-items: center; gap: 3px; color: #8a8a8a; }
.wi-keys kbd {
  min-width: 18px;
  padding: 1px 5px;
  background: #2d2d2d;
  border: 1px solid #3c3c3c;
  border-radius: 3px;
  font: inherit;
  font-size: 11px;
  line-height: 15px;
  text-align: center;
  color: #cccccc;
}
.wi-keys i { font-style: normal; color: #6b6b6b; }
.sidebar-empty { padding: 12px 16px; color: #8a8a8a; }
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
/* Nothing to commit: VSCode dims the whole bar (button + chevron) to 40%. */
.commit-row.row-disabled { opacity: 0.4; pointer-events: none; }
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
  background: #252526;
  border-bottom: 1px solid #1e1e1e;
  height: 35px;
  flex-shrink: 0;
}
.tab-side {
  display: flex;
  align-items: center;
  gap: 6px;
  padding: 0 14px;
  height: 35px;
  line-height: 35px;
  background: #1e1e1e;
  border-right: 1px solid #252526;
  min-width: 0;
  box-shadow: inset 0 1px 0 #2a2d2e;
}
.tab-icon { width: 14px; height: 14px; flex: none; color: #c5c5c5; }
.tab-name { color: #e0e0e0; font-size: 13px; }
.tab-name.deleted { color: #f48771; }
.tab-name.unmodified { font-style: italic; }
.tab-deleted { color: #f48771; font-size: 11px; }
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
.diff-toolbar { margin-left: auto; display: flex; align-items: center; gap: 2px; padding: 0 8px 0 10px; }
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
.pb-caret { font-size: 9px; color: #858585; }
.path-menu {
  position: absolute; top: 100%; left: 0; margin-top: 2px; z-index: 60;
  width: 260px; max-width: calc(100vw - 40px); max-height: 320px;
  overflow-y: auto; overflow-x: hidden;
  background: #252526; border: 1px solid #454545;
  box-shadow: 0 2px 8px rgba(0, 0, 0, 0.45); padding: 4px 0;
  font-family: monospace; font-size: 12px;
  scrollbar-width: thin;
  scrollbar-color: #4a4a4a #252526;
}
/* dark scrollbar that blends with the menu background (no horizontal bar) */
.path-menu::-webkit-scrollbar { width: 10px; height: 10px; }
.path-menu::-webkit-scrollbar-track { background: #252526; }
.path-menu::-webkit-scrollbar-thumb { background: #4a4a4a; border: 2px solid #252526; border-radius: 6px; }
.path-menu::-webkit-scrollbar-thumb:hover { background: #5f5f5f; }
.path-menu::-webkit-scrollbar-corner { background: #252526; }
.path-menu-item {
  padding: 4px 12px; color: #cccccc; cursor: pointer; white-space: nowrap;
  overflow: hidden; text-overflow: ellipsis;
}
.pm-chevron { color: #858585; margin-right: 4px; font-size: 11px; }
.path-menu-item:hover { background: #04395e; color: #ffffff; }
.path-menu-item.active { background: #094771; color: #ffffff; }
.path-menu-empty { padding: 4px 12px; color: #858585; }

/* diff table (VSCode diff editor colors) */
.d2h-split { flex: 1; min-height: 0; display: flex; }
/* plain single-file editor (file with no git changes) */
.plain-editor {
  flex: 1; min-height: 0; display: flex; overflow: hidden;
  background: #1e1e1e; color: #d4d4d4;
  font-family: "Menlo", "Consolas", monospace; font-size: 13px; line-height: 1.6;
}
.plain-gutter {
  flex: 0 0 48px; overflow: hidden; padding: 0 6px;
  text-align: right; color: #858585; user-select: none;
  border-right: 1px solid #2d2d2d; background: #1e1e1e;
}
.plain-gutter > div { height: 20.8px; }
.plain-code {
  flex: 1; min-width: 0; margin: 0; padding: 0 6px;
  border: none; outline: none; resize: none;
  background: #1e1e1e; color: #d4d4d4;
  font: inherit; line-height: 1.6;
  white-space: pre; overflow: auto; caret-color: #aeafad;
  scrollbar-width: thin; scrollbar-color: #4a4a4a #1e1e1e;
}
.plain-code::-webkit-scrollbar { width: 12px; height: 12px; }
.plain-code::-webkit-scrollbar-track { background: #1e1e1e; }
.plain-code::-webkit-scrollbar-thumb { background: #4a4a4a; border: 2px solid #1e1e1e; border-radius: 6px; }
.plain-code::-webkit-scrollbar-corner { background: #1e1e1e; }
.d2h-pane { flex: 1; min-width: 0; overflow: auto; }
/* draggable splitter between the two comparison views (vscode sash: 4px) */
.d2h-splitter {
  flex: 0 0 4px;
  cursor: col-resize;
  position: relative;
  background: #1e1e1e;
  z-index: 5;
}
/* hover/drag line: sash.hoverBorder -> focusBorder #007FD4, rounded 2px */
.d2h-splitter::before {
  content: ''; position: absolute; left: 0; top: 1px;
  width: 100%; height: calc(100% - 2px);
  border-radius: 2px; background: transparent;
  transition: background-color .1s ease-out;
}
/* grip: three 2px dots (vscode modern sash), #CCCCCC at 40% */
.d2h-splitter::after {
  content: ''; position: absolute; left: 50%; top: 50%;
  width: 2px; height: 2px; border-radius: 50%;
  transform: translate(-50%, -50%);
  background: #cccccc66; color: #cccccc66;
  box-shadow: 0 -5px currentColor, 0 5px currentColor;
  transition: opacity .15s ease-out;
}
.d2h-splitter:hover::before, .d2h-splitter.resizing::before { background: #007FD4; }
.d2h-splitter:hover::after, .d2h-splitter.resizing::after { opacity: 0; }
/* block-action gutter: right edge of the left pane (after its code), pinned on
   horizontal scroll; the two buttons are centered on the line. */
.d2h-pane .act-cell { width: 40px; padding: 0; background: #1e1e1e; position: sticky; right: 0; z-index: 1; vertical-align: top; }
/* Reserve real width for the gutter: the buttons are absolutely positioned, so
   without in-flow content the column collapses to 0 and the buttons straddle the
   splitter. */
.d2h-pane .act-cell::before { content: ''; display: inline-block; width: 40px; height: 0; }
.d2h-pane .act-cell.has-actions { z-index: 3; }
.d2h col.col-act { background: none; width: 40px; }
.blk-actions {
  position: absolute; top: 50%; left: 50%; transform: translate(-50%, -50%);
  display: flex; flex-direction: column; z-index: 1;
}
.blk-btn {
  display: flex; align-items: center; justify-content: center;
  width: 20px; height: 20.8px; margin: 0; padding: 0;
  background: transparent; border: none; color: #c5c5c5; cursor: pointer;
  border-radius: 2px;
}
.blk-btn:hover { background: rgba(255, 255, 255, 0.12); color: #ffffff; }
/* borderless, arrow-less scrollbars that appear only while hovering that side */
.d2h-pane::-webkit-scrollbar { width: 12px; height: 16px; }
.d2h-pane::-webkit-scrollbar-track { background: transparent; }
.d2h-pane::-webkit-scrollbar-corner { background: transparent; }
.d2h-pane::-webkit-scrollbar-button { display: none; width: 0; height: 0; }
.d2h-pane::-webkit-scrollbar-thumb {
  background: transparent;
  border: 3px solid transparent;
  background-clip: content-box;
  border-radius: 6px;
}
.d2h-pane:hover::-webkit-scrollbar-thumb { background: rgba(121, 121, 121, 0.55); background-clip: content-box; }
/* left side: hide its vertical bar (a single vertical scrollbar lives on the right) */
.d2h-pane.left::-webkit-scrollbar { width: 0; height: 16px; }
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
table.d2h td.code.old { }
/* The empty side of an added/deleted row must still occupy a line box; otherwise
   its <tr> collapses to 0 height in that pane and the two panes' rows drift apart
   vertically (fold hints end up on different lines). A zero-width space fixes it. */
table.d2h td.code.empty::after { content: "\200b"; }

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
.fold-toggle {
  display: inline-flex;
  align-items: center;
  justify-content: center;
  background: transparent;
  border: none;
  border-radius: 2px;
  color: #a0a0a0;
  cursor: pointer;
  margin-right: 8px;
  padding: 0;
  vertical-align: middle;
}
.fold-toggle:hover { color: #3794ff; }
.fold-label { vertical-align: middle; }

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
</style>
