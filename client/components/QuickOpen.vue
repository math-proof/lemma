<template>
  <div class="quick-open-backdrop" @click="close()">
    <div class="quick-open" @click.stop>
      <div class="quick-open-field">
        <input class="quick-open-input" v-model="query" spellcheck="false"
               placeholder="Search files by name (append : to go to line or @ to go to symbol), or paste a link"
               @input="activeIndex = 0" @keydown="onKeydown" />
      </div>
      <div class="quick-open-list">
        <div v-for="(row, i) in rows" :key="row" class="quick-open-item"
             :class="{ active: i === activeIndex }" @mousemove="activeIndex = i" @click="pick(row)">
          <span class="codicon codicon-file qo-icon" aria-hidden="true"></span>
          <span class="qo-name">{{ base(row) }}</span>
          <span class="qo-dir">{{ dir(row) }}</span>
        </div>
        <div v-if="!rows.length" class="quick-open-empty">
          {{ loading ? 'Loading…' : 'No matching files' }}
        </div>
      </div>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import axios from "axios";

// Module-level cache: the file index is fetched once per page load even though
// the overlay is unmounted every time it closes (same as the old parent state).
let filesCache = [];

/* Pasted browser links end with a GitHub line anchor (`…/Variance.lean#L18-L22`).
   The fragment is a line target, not part of the path, so split it off before
   matching/opening — otherwise the whole string is treated as a filename. */
const LINE_FRAGMENT = /#L(\d+)(?:-L(\d+))?$/i;

function parseTarget(raw) {
  // Windows Explorer copies WSL paths as \\wsl.localhost\Distro\home\…
  const s = String(raw || '').trim()
    .replace(/^"(.+)"$/, '$1')
    .replace(/\\/g, '/')
    .replace(/^\/{2,}wsl(?:\.localhost|\$)\/[^/]+(?=\/)/i, '');
  const m = LINE_FRAGMENT.exec(s);
  if (!m) return { path: s, line: 0, endLine: 0 };
  return {
    path: s.slice(0, m.index),
    line: Number(m[1]) || 0,
    // Only `#L18-L22` (a range) selects; `#L18` just lands the caret on the line.
    endLine: Number(m[2]) || 0,
  };
}

const self = new Vue({
  data() {
    return {
      query: '',
      activeIndex: 0,
      files: filesCache,
      loading: false,
      // Exact repo-relative path validated outside the git index (ignored
      // files such as tmp/*.md are absent from api/files.json). For a pasted
      // absolute path, `probedQuery` is the raw query and `probedPath` is the
      // longest repo-relative suffix that exists on disk.
      probedPath: '',
      probedQuery: '',
      probedExists: false,
    };
  },

  computed: {
    /* Filtered file list for Ctrl+P quick open (VSCode "Go to File").
       Ranking: basename prefix > basename substring > full-path substring
       > fuzzy subsequence. Empty query lists every file, path-sorted. */
    rows() {
      const files = this.files;
      // `#L18-L22` is a line anchor, not part of the file path.
      const raw = parseTarget(this.query).path;
      const q = raw.toLowerCase();
      if (!q) return files.slice(0, 100);
      const score = (p) => {
        const lower = p.toLowerCase();
        // Prefer an exact path or the longest matching checkout-relative suffix.
        if (lower === q || q.endsWith('/' + lower)) return -p.length - 1;
        const base = lower.slice(lower.lastIndexOf('/') + 1);
        if (base.startsWith(q)) return 0;
        if (base.includes(q)) return 1;
        if (lower.includes(q)) return 2;
        // An absolute path pasted from the OS (/home/user/repo/Lemma/…/Lt.lean)
        // ends with the repo-relative path, so match the suffix instead.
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
        if (s !== -1) scored.push({ p, s, len: p.length });
      }
      scored.sort((a, b) => (a.s - b.s) || (a.len - b.len) || a.p.localeCompare(b.p));
      const out = scored.slice(0, 100).map((x) => x.p);
      if (this.probedExists && this.probedQuery === raw) {
        const at = out.indexOf(this.probedPath);
        if (at >= 0) out.splice(at, 1);
        out.unshift(this.probedPath);
      }
      // An absolute path outside the repo (e.g. a Lean toolchain source under
      // ~/.elan) is not in the index; offer the path itself so Enter opens it.
      if (!out.length && raw.startsWith('/')) return [raw];
      return out;
    },
  },

  mounted() {
    this.$nextTick(() => {
      const input = this.$el.querySelector('.quick-open-input');
      if (input) input.focus();
    });
    if (!filesCache.length) this.loadFiles();
  },

  watch: {
    query() {
      this.probeExactPath();
    },
  },

  methods: {
    /* Gitignored files are intentionally absent from api/files.json. Stat an
       exact repo-relative path through the same safe endpoint Explorer uses;
       a hit adds a single row without indexing tmp/ or .lake/packages. */
    probeExactPath() {
      const raw = parseTarget(this.query).path;
      const seq = (this._probeSeq || 0) + 1;
      this._probeSeq = seq;
      this.probedPath = '';
      this.probedQuery = '';
      this.probedExists = false;
      if (!raw || raw.includes('\n')) return;
      let paths;
      if (raw.startsWith('/')) {
        // An OS-absolute path may still point inside the checkout (e.g. a
        // gitignored `.lake/packages` source). Only the suffix after the repo
        // root is a valid api/git/file.json path, so stat every suffix from
        // longest to shortest. Paths outside the repo have no such hit and
        // stay absolute for api/file/external.json.
        const parts = raw.split('/').filter(Boolean);
        paths = parts.map((_, i) => parts.slice(i).join('/')).filter(Boolean);
      } else {
        if (!raw.includes('/') && !/\.[A-Za-z0-9]+$/.test(raw)) return;
        paths = [raw];
      }
      if (!paths.length) return;
      axios.post('api/exists.json', { paths }).then(({ data }) => {
        if (this._probeSeq !== seq || parseTarget(this.query).path !== raw) return;
        const hit = paths.find((p) => data?.exists?.[p] === true);
        if (hit) {
          this.probedPath = hit;
          this.probedQuery = raw;
          this.probedExists = true;
        }
      }).catch(() => { /* not a readable path — keep index results */ });
    },
    async loadFiles() {
      this.loading = true;
      try {
        const { data } = await axios.get('api/files.json');
        if (data && data.ok && Array.isArray(data.files)) {
          filesCache = data.files;
          this.files = filesCache;
        }
      } catch (e) {
        /* leave empty; the overlay shows "No matching files" */
      } finally {
        this.loading = false;
      }
    },
    onKeydown(e) {
      const n = this.rows.length;
      if (e.key === 'ArrowDown') {
        e.preventDefault();
        if (n) this.activeIndex = (this.activeIndex + 1) % n;
        this.scrollIntoView();
      } else if (e.key === 'ArrowUp') {
        e.preventDefault();
        if (n) this.activeIndex = (this.activeIndex - 1 + n) % n;
        this.scrollIntoView();
      } else if (e.key === 'Enter') {
        e.preventDefault();
        const p = this.rows[this.activeIndex] || this.rows[0];
        if (p) this.pick(p);
      } else if (e.key === 'Escape') {
        e.preventDefault();
        this.close();
      }
    },
    scrollIntoView() {
      this.$nextTick(() => {
        const el = this.$el.querySelector('.quick-open-item.active');
        if (el && el.scrollIntoView) el.scrollIntoView({ block: 'nearest' });
      });
    },
    pick(row) {
      if (!row) return;
      const t = parseTarget(this.query);
      // Carry the pasted `#L18-L22` anchor only when it really points at this
      // file (the query may be an absolute path while the row is repo-relative).
      const r = String(row);
      const target = t.line && t.path && (r === t.path || r.endsWith(t.path) || t.path.endsWith(r))
        ? { line: t.line, endLine: t.endLine }
        : null;
      this.close();
      this.$parent?.openFileForEdit({ path: row, ...(target || {}) });
    },
    /* Closing only flips the parent's overlay flag (the component is v-if'd). */
    close() {
      if (this.$parent) this.$parent.quickOpen = false;
    },
    base(p) {
      const s = String(p || '');
      return s.slice(s.lastIndexOf('/') + 1);
    },
    dir(p) {
      const s = String(p || '');
      const i = s.lastIndexOf('/');
      return i >= 0 ? s.slice(0, i) : '';
    },
  },
});

const { query, activeIndex, loading, rows, onKeydown, pick, close, base, dir } = self.globals;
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
