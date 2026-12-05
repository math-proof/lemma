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
      <span v-if="notice" class="sb-item sb-notice" :class="notice.type" :title="notice.text" role="status" aria-live="polite">{{ notice.text }}</span>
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
import axios from "axios";

const emit = defineEmits(['clear-notice']);

const props = defineProps({
  status: Object,
  hasChanges: Boolean,
  blameRequest: Number,
  cursorLine: Number,
  cursorCol: Number,
  fileLanguage: String,
  notice: Object,            // transient operation feedback from the parent
});

const self = new Vue({
  props,

  data() {
    return { blame: {} };
  },

  computed: {
    /* Active editor file; owned by vscode.vue and read through $parent. */
    selected() {
      return this.$parent?.selected ?? null;
    },
    blameEntry() {
      const b = this.blame || {};
      if (b[this.cursorLine]) return b[this.cursorLine];
      for (let n = this.cursorLine - 1; n >= 1; n--) if (b[n]) return b[n];
      return null;
    },
    blameText() {
      const e = this.blameEntry;
      if (!e) return 'Not Committed Yet';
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
  },

  watch: {
    'selected.path'() { this.scheduleBlame(); },
    blameRequest() { this.scheduleBlame(); },
    notice() { this.scheduleNoticeClear(); },
  },

  mounted() {
    this.loadBlame();
    this.scheduleNoticeClear();
  },

  unmounted() {
    if (this._blameTimer) clearTimeout(this._blameTimer);
    if (this._noticeTimer) clearTimeout(this._noticeTimer);
  },

  methods: {
    scheduleNoticeClear() {
      if (this._noticeTimer) clearTimeout(this._noticeTimer);
      if (!this.notice) return;
      this._noticeTimer = setTimeout(() => {
        this._noticeTimer = null;
        emit('clear-notice');
      }, 4000);
    },
    scheduleBlame() {
      if (this._blameTimer) clearTimeout(this._blameTimer);
      this._blameTimer = setTimeout(() => { this._blameTimer = null; this.loadBlame(); }, 0);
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
      const path = this.selected?.path || '';
      const request = (this._blameSeq || 0) + 1;
      this._blameSeq = request;
      this.blame = {};
      if (!path) return;
      try {
        const { data } = await axios.get('api/git/blame.json', { params: { path } });
        if (request === this._blameSeq && path === (this.selected?.path || '') && data?.ok) {
          this.blame = data.lines || {};
        }
      } catch {
        if (request === this._blameSeq) this.blame = {};
      }
    },
  },
});

const { selected, blameText, blameTooltip } = self.globals;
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
.sb-left { flex: 1 1 auto; min-width: 0; overflow: hidden; }
.sb-right { flex: 0 0 auto; }
.sb-item { padding: 0 4px; cursor: default; white-space: nowrap; }
.sb-item:hover { background: rgba(255,255,255,0.12); }
.sb-branch, .sb-sync { display: inline-flex; align-items: center; gap: 4px; flex-shrink: 0; }
.sb-notice {
  min-width: 0;
  max-width: min(52vw, 820px);
  overflow: hidden;
  text-overflow: ellipsis;
}
.sb-notice.ok { color: #89d185; }
.sb-notice.err { color: #f48771; }
.sb-blame { display: inline-flex; align-items: center; gap: 4px; }
.sb-blame-icon { flex-shrink: 0; opacity: 0.9; }
.sb-branch { font-weight: 600; }
</style>
