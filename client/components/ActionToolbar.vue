<template>
  <!-- Diff editor action toolbar (top-right): shown only while a git diff is
       the active editor. Purely presentational — all state lives in the parent. -->
  <div class="diff-toolbar">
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
    <button class="tb-btn" :class="{ active: foldsCollapsed }" title="Toggle Collapse Unchanged Regions" @click="toggleFolds()">
      <svg viewBox="0 0 16 16" width="16" height="16" fill="none" stroke="currentColor" stroke-width="1.1" stroke-linejoin="round" aria-hidden="true"><path d="M8 3.2 3 2v10l5 1.2 5-1.2V2L8 3.2z"/><path d="M8 3.2v10"/></svg>
    </button>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";

const self = new Vue({
  computed: {
    /* Diff display toggles are owned by vscode.vue. */
    showWhitespace() {
      return this.$parent?.showWhitespace ?? false;
    },
    foldsCollapsed() {
      return this.$parent?.foldsCollapsed ?? false;
    },
  },

  methods: {
    /* Actions act on the diff editor state owned by vscode.vue. */
    openFile() {
      this.$parent?.openFile?.();
    },
    /* Jump to the previous/next changed block (VSCode Shift+Alt+F5 / Alt+F5).
       Row list, current-change index and the fold map live in vscode.vue; the
       scroll target is the diff pane's DOM. */
    gotoChange(dir) {
      const p = this.$parent;
      if (!p) return;
      const rows = (p.diff && p.diff.rows) || [];
      const starts = [];
      for (let k = 0; k < rows.length; k++) {
        if (rows[k].kind !== 'context' && (k === 0 || rows[k - 1].kind === 'context')) starts.push(k);
      }
      if (!starts.length) return;
      let i = p.changeIdx;
      if (i < 0 || i >= starts.length) i = dir > 0 ? -1 : starts.length;
      i += dir > 0 ? 1 : -1;
      if (i < 0) i = 0;
      if (i >= starts.length) i = starts.length - 1;
      p.changeIdx = i;
      p.$nextTick(() => {
        const td = document.querySelector('td.code.new[data-row-idx="' + starts[i] + '"]');
        const pane = td && td.closest('.d2h-pane');
        const tr = td && td.closest('tr');
        if (pane && tr) pane.scrollTop = Math.max(0, tr.offsetTop - pane.clientHeight / 2);
      });
    },
    toggleWhitespace() {
      const p = this.$parent;
      if (p) p.showWhitespace = !p.showWhitespace;
    },
    /* Collapse every unchanged region, or unfold them all when already collapsed. */
    toggleFolds() {
      const p = this.$parent;
      if (!p) return;
      const folds = (p.viewRows || []).filter(r => r.type === 'fold');
      if (!folds.length) return;
      if (folds.some(f => !f.expanded)) {
        const next = { ...p.expandedFolds };
        folds.forEach(f => { next[f.key] = true; });
        p.expandedFolds = next;
      } else {
        p.expandedFolds = {};
      }
    },
  },
});

const { showWhitespace, foldsCollapsed, openFile, gotoChange, toggleWhitespace, toggleFolds } = self.globals;
</script>

<style scoped>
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
</style>
