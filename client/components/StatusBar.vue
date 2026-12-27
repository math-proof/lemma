<template>
  <!-- VSCode status bar -->
  <div class="status-bar">
    <div class="sb-left">
      <strong v-if="self.$parent?.readOnly !== false" class="sb-item">Read-only</strong>
      <span class="sb-item sb-remote" :title="remoteTooltip">
        <span class="codicon codicon-remote" aria-hidden="true"></span>
        WSL: {{ wslDistro }}
      </span>
      <span class="sb-item sb-branch" :title="branchTooltip">
        <span class="codicon codicon-git-branch" aria-hidden="true"></span>
        {{ status.branch || '(no branch)' }}{{ unstagedCount ? '*' : '' }}{{ stagedCount ? '+' : '' }}
      </span>
      <span class="sb-item sb-sync" :title="syncTooltip">
        <span class="codicon codicon-sync" aria-hidden="true"></span>
        <template v-if="status.ahead || status.behind">{{ status.behind }}↓ {{ status.ahead }}↑</template>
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

/* Stable fallback so prop-less computed reads don't churn. */
const EMPTY_STATUS = { staged: [], changes: [] };

const self = new Vue({
  data() {
    return { blame: {} };
  },

  computed: {
    /* Git status / caret / notice are owned by vscode.vue. */
    status() {
      return this.$parent?.currentStatus ?? EMPTY_STATUS;
    },
    notice() {
      return this.$parent?.notice ?? null;
    },
    blameRequest() {
      return this.$parent?.blameRequest ?? 0;
    },
    cursorLine() {
      return this.$parent?.cursorLine ?? 1;
    },
    cursorCol() {
      return this.$parent?.cursorCol ?? 1;
    },
    fileLanguage() {
      return this.$parent?.fileLanguage ?? '';
    },
    /* Active editor file; owned by vscode.vue and read through $parent. */
    selected() {
      return this.$parent?.selected ?? null;
    },
    /* WSL distro shown in the window title (server renders it there). */
    wslDistro() {
      const m = String(document.title || '').match(/\[WSL:\s*([^\]]+)\]/);
      return m ? m[1] : 'Ubuntu-22.04';
    },
    remoteTooltip() {
      return `Running in ${this.wslDistro} (WSL 2)`;
    },
    stagedCount() {
      return Array.isArray(this.status?.staged) ? this.status.staged.length : 0;
    },
    unstagedCount() {
      return Array.isArray(this.status?.changes) ? this.status.changes.length : 0;
    },
    branchTooltip() {
      const branch = this.status?.branch || '(no branch)';
      const rootPath = this.status?.root || '';
      const root = rootPath ? String(rootPath).replace(/[\\/]+$/, '').split(/[\\/]/).pop() : 'lean';
      return `${root} (Git) - ${branch}${this.unstagedCount ? '*' : ''}${this.stagedCount ? '+' : ''}, Checkout Branch/Tag...`;
    },
    syncTooltip() {
      const { ahead = 0, behind = 0, upstream } = this.status || {};
      if (!ahead && !behind) return upstream ? `Synchronize Changes with ${upstream}` : 'Synchronize Changes';
      const parts = [];
      if (behind) parts.push(`${behind} behind`);
      if (ahead) parts.push(`${ahead} ahead`);
      return `Synchronize Changes (${parts.join(', ')})`;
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
        this.clearNotice();
      }, 4000);
    },
    /* Timed feedback is owned by the parent's `notice` field. */
    clearNotice() {
      if (this.$parent) this.$parent.notice = null;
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

const {
  status, notice, cursorLine, cursorCol, fileLanguage,
  selected, wslDistro, remoteTooltip, stagedCount, unstagedCount, branchTooltip, syncTooltip,
  blameText, blameTooltip,
} = self.globals;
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
/* Remote (WSL) pill: VSCode paints the whole status bar remote block blue. */
.sb-remote {
  display: inline-flex;
  align-items: center;
  gap: 5px;
  align-self: stretch;
  margin: 0 6px 0 -8px;
  padding: 0 10px;
  background: #007acc;
  color: #ffffff;
  font-weight: 600;
}
.sb-remote:hover { background: #1f8ad2; }
.sb-remote .codicon { font-size: 14px; }
.sb-branch .codicon, .sb-sync .codicon { font-size: 14px; }
/* Scoped copy of the codicon base (the @font-face is in vscode.ejs). */
.codicon {
  font: normal normal normal 16px/1 codicon;
  display: inline-block;
  text-align: center;
  text-rendering: auto;
  -webkit-font-smoothing: antialiased;
}
.codicon-remote::before { content: "\eb3a"; }
.codicon-git-branch::before { content: "\ea68"; }
.codicon-sync::before { content: "\ea77"; }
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
