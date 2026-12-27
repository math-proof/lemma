<template>
  <!-- Editor tab strip (order/contents come from vscode.vue's editorTabs) -->
  <div class="tabs-strip">
    <div v-for="tab in tabs" :key="tab.kind + ':' + tab.path"
         class="tab-side" :class="{ active: tabActive(tab), dirty: tabActive(tab) && isDirty }"
         :title="tabTooltip(tab)"
         @click="activateTab(tab)">
      <span v-if="tab.kind === 'search'" class="codicon codicon-search tab-icon tab-search-icon" aria-hidden="true"></span>
      <svg v-else class="tab-icon" viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M9 1.5H4.5c-.55 0-1 .45-1 1v11c0 .55.45 1 1 1h7c.55 0 1-.45 1-1V5z"/><path d="M9 1.5V5h3.5"/></svg>
      <span class="tab-name" :class="{ preview: tab.kind === 'preview' && !tab.pinned, deleted: tab.kind !== 'search' && ((tabActive(tab) && selectedDeleted) || tabMissing(tab)) }">{{ tabLabel(tab) }}<template v-if="tab.kind === 'preview'"> {{ tab.staged ? '(Index)' : '(Working Tree)' }}</template></span>
      <span v-if="tab.kind !== 'search' && tabActive(tab) && selected && selected.staged" class="tab-lock codicon codicon-lock" title="Read Only (staged)" aria-hidden="true"></span>
      <span v-if="tab.kind !== 'search' && tabActive(tab) && isDirty" class="dirty-dot" title="Unsaved changes — Ctrl+S to save"></span>
      <span v-if="tab.kind !== 'search' && tabActive(tab) && (selectedDeleted || missingPaths[tab.path])" class="tab-deleted">(Deleted)</span>
      <button class="tab-close" title="Close (Ctrl+Alt+W)" @click.stop="closeTab(tab)">×</button>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import {
  leanPageHref,
  tabLabel as sharedTabLabel,
  tabActive as sharedTabActive,
  tabMissing as sharedTabMissing,
} from "../js/editorTabs.js";

const self = new Vue({
  data() {
    return {
      /* Maximum entries in Open Editors (preview + pinned + search tabs).
         vscode.vue's trimOpenEditors() reads this through $parent.OpenEditorTabs
         when evicting old tabs. */
      openEditorsLimit: 20,
    };
  },

  computed: {
    /* Tab strip contents and editor state are owned by vscode.vue. */
    tabs() {
      return this.$parent?.editorTabs ?? [];
    },
    isDirty() {
      return this.$parent?.isDirty ?? false;
    },
    selectedDeleted() {
      return this.$parent?.selectedDeleted ?? false;
    },
    missingPaths() {
      return this.$parent?.missingPaths ?? {};
    },
    status() {
      return this.$parent?.currentStatus ?? {};
    },
    /* Active editor file; owned by vscode.vue and read through $parent. */
    selected() {
      return this.$parent?.selected ?? null;
    },
    /* Whether a search editor tab is the active editor; owned by vscode.vue. */
    searchEditorActive() {
      return this.$parent?.searchEditorActive ?? false;
    },
  },

  mounted() {
    // Restored tabs can already be selected before the watchers are installed.
    this.queueReveal();
    this.stripObserver = new ResizeObserver(() => this.revealActiveTab());
    this.stripObserver.observe(this.$el);
  },

  unmounted() {
    this.stripObserver.disconnect();
  },

  watch: {
    /* Keep the active tab visible when the strip overflows: VSCode scrolls
       the tab bar so a newly opened file's tab is never clipped off-screen. */
    selected() { this.queueReveal(); },
    tabs() { this.queueReveal(); },
    missingPaths() { this.queueReveal(); },
    searchEditorActive() { this.queueReveal(); },
  },

  methods: {
    /* Tab clicks act on the editor state owned by vscode.vue. */
    activateTab(tab) {
      if (tab.kind !== 'search' && this.tabActive(tab) && !this.selectedDeleted && !this.tabMissing(tab)) {
        const href = leanPageHref(tab.path);
        if (href) {
          window.open(href, '_blank', 'noopener');
          return;
        }
      }
      this.$parent?.activateTab?.(tab);
    },
    /* Close one tab. This strip is mounted whenever a tab exists, so it owns the
       behaviour: an inactive plain/preview tab is dropped from the parent's tab
       lists, the active one closes the file itself, and search tabs go through
       the parent's search-tab bookkeeping. Explorer.vue reaches this method for
       its Open Editors × buttons too. */
    closeTab(tab) {
      if (!tab) return;
      const p = this.$parent;
      if (!p) return;
      if (tab.kind === 'search') { p.closeSearchTab?.(tab); return; }
      if (!this.tabActive(tab)) {
        if (tab.kind === 'plain') p.plainTabs = p.plainTabs.filter((t) => t.path !== tab.path);
        else if (p.previewTab && p.previewTab.path === tab.path) p.previewTab = null;
        return;
      }
      p.closeFile?.();
    },
    /* Tab semantics are shared with OpenEditors.vue (client/js/editorTabs.js). */
    tabLabel(tab) {
      return sharedTabLabel(tab);
    },
    tabActive(tab) {
      return sharedTabActive(tab, this.selected, this.searchEditorActive);
    },
    tabMissing(tab) {
      return sharedTabMissing(tab, this.missingPaths);
    },
    queueReveal() {
      this.$nextTick(() => this.revealActiveTab());
    },
    revealActiveTab() {
      if (!this.$el || typeof this.$el.querySelector !== 'function') return;
      const strip = this.$el;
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
      if (tab.kind === 'search') return tab.label || 'Search';
      if (tab.untitled) return tab.path;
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
  },
});

const { tabs, isDirty, selectedDeleted, missingPaths, selected, tabLabel, tabActive, tabMissing, tabTooltip, activateTab, closeTab } = self.globals;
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
.codicon-lock::before { content: "\ea75"; }
.codicon-search::before { content: "\ea6d"; }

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
.tab-search-icon { width: 16px; height: 16px; font-size: 14px; line-height: 16px; }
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
</style>
