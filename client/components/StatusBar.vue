<template>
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
</template>

<script setup>
import Vue from "../js/vue.js";

const props = defineProps({
  status: Object,
  hasChanges: Boolean,
  selected: Object,
  blameTooltip: String,
  blameText: String,
  cursorLine: Number,
  cursorCol: Number,
  fileLanguage: String,
});

// Pure presentational component: the template binds the props directly.
new Vue({ props });
</script>

<style scoped>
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
