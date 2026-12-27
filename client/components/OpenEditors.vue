<template>
  <!-- Open Editors (list order is owned by vscode.vue: preview tab + pinned tabs) -->
  <div class="ex-section">
    <div class="group-title" @click="toggleOpen">
      <span class="caret" :class="{ collapsed: !open }"><svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 6l4 4 4-4"/></svg></span>
      <span class="gt-label">Open Editors</span>
      <div class="group-actions" @click.stop>
        <button v-if="!readOnly" class="icon-btn" title="New Untitled Text File" @click="$emit('new-untitled')"><span class="codicon codicon-new-file" aria-hidden="true"></span></button>
        <button v-if="!readOnly" class="icon-btn" title="Save All" @click="$emit('save-all')"><span class="codicon codicon-save-all" aria-hidden="true"></span></button>
        <button class="icon-btn" title="Close All Editors" @click="$emit('close-all')"><span class="codicon codicon-close-all" aria-hidden="true"></span></button>
      </div>
    </div>
    <div v-show="open" class="file-list">
      <div v-for="tab in tabs" :key="tab.kind + ':' + tab.path"
           class="file-item ex-row" :class="{ active: tabActive(tab) }"
           @click="$emit('activate-tab', tab)">
        <span v-if="tab.kind === 'search'" class="codicon codicon-search ex-icon" aria-hidden="true"></span>
        <span v-else class="codicon codicon-file ex-icon" aria-hidden="true"></span>
        <span class="file-name" :class="{ preview: tab.kind === 'preview' && !tab.pinned, deleted: tab.kind !== 'search' && tabMissing(tab) }">
          <span class="basename">{{ tabLabel(tab) }}</span>
        </span>
        <button class="icon-btn ex-close" title="Close Editor" @click.stop="$emit('close-tab', tab)"><span class="codicon codicon-close" aria-hidden="true"></span></button>
      </div>
      <div v-if="!tabs.length" class="ex-empty">No open editors</div>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import {
  tabLabel as sharedTabLabel,
  tabActive as sharedTabActive,
  tabMissing as sharedTabMissing,
} from "../js/editorTabs.js";

const props = defineProps({
  readOnly: Boolean,
  tabs: Array,            // editorTabs: [{ kind: 'preview'|'plain', path, staged? }]
  open: Boolean,         // section expanded; persisted by vscode.vue
  missingPaths: Object,
  searchEditorActive: Boolean,
});
const emit = defineEmits(['activate-tab', 'close-tab', 'new-untitled', 'save-all', 'close-all', 'toggle-open']);

const self = new Vue({
  props,

  computed: {
    /* Active editor file. Its $parent is Explorer, which exposes the same
       vscode-owned value, so the read chains through one component. */
    selected() {
      return this.$parent?.selected ?? null;
    },
  },

  methods: {
    toggleOpen() { emit('toggle-open', !this.open); },
    /* Tab semantics are shared with OpenEditorTabs.vue (client/js/editorTabs.js). */
    tabLabel(tab) {
      return sharedTabLabel(tab);
    },
    tabActive(tab) {
      return sharedTabActive(tab, this.selected, this.searchEditorActive);
    },
    tabMissing(tab) {
      return sharedTabMissing(tab, this.missingPaths);
    },
  },
});

const { toggleOpen, tabLabel, tabActive, tabMissing } = self.globals;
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
.codicon-search::before { content: "\ea6d"; }
.codicon-new-file::before { content: "\ea7f"; }
.codicon-save-all::before { content: "\eb49"; }
.codicon-close-all::before { content: "\eac1"; }
.codicon-close::before { content: "\ea76"; }

.ex-section { flex: 0 0 auto; display: flex; flex-direction: column; min-height: 0; }

/* shared group header / rows (copied: scoped styles do not cross components) */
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
.file-name.preview .basename { font-style: italic; }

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
.icon-btn .codicon { font-size: 16px; }

.ex-row {
  height: 22px;
  display: flex;
  align-items: center;
  gap: 3px;
  padding-right: 8px;
  cursor: pointer;
  user-select: none;
  white-space: nowrap;
}
.ex-row:hover { background: #2a2d2e; }
.ex-row.active { background: #37373d; }
.ex-icon { font-size: 16px; flex: none; color: #c5c5c5; }
.ex-close {
  display: none;
  width: 20px;
  height: 20px;
  padding: 0;
}
.ex-row:hover .ex-close { display: inline-flex; }
.ex-close .codicon { font-size: 14px; }
.ex-empty {
  padding: 4px 12px;
  font-size: 12px;
  color: #8c8c8c;
}
</style>
