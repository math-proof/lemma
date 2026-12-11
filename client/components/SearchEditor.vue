<template>
  <!-- Search editor body (its tab is rendered by OpenEditorTabs.vue) -->
  <div class="search-editor">
    <div class="se-header">
      <div class="se-query-row">
        <input class="se-query" v-model="draftQuery" spellcheck="false" placeholder="Search"
               @keydown.enter.prevent="run" />
        <!-- Same tool toggles as the Search sidebar (Aa / ab / .*) -->
        <button class="se-toggle" :class="{ on: draftCase }" title="Match Case"
                @click="toggle('caseSensitive')">Aa</button>
        <button class="se-toggle" :class="{ on: draftWord }" title="Match Whole Word"
                @click="toggle('wholeWord')">ab</button>
        <button class="se-toggle" :class="{ on: draftRegex }" title="Use Regular Expression"
                @click="toggle('regex')">.*</button>
        <span v-if="results" class="se-count">{{ results.total }}</span>
      </div>
      <div class="se-label">files to include</div>
      <input class="se-input" v-model="draftInclude" spellcheck="false"
             @keydown.enter.prevent="run" />
      <div class="se-label">files to exclude</div>
      <input class="se-input" v-model="draftExclude" spellcheck="false"
             @keydown.enter.prevent="run" />
    </div>
    <div class="se-body">
      <div v-if="results" class="se-summary">{{ resultSummary }}</div>
      <div v-for="f in files" :key="f.path" class="se-file">
        <div class="se-file-head"><span class="se-file-name">{{ f.path }}:</span></div>
        <div v-for="m in f.matches" :key="m.line" class="se-match"
             @click="openResult(f.path, m.line)">
          <span class="sr-line">{{ m.line }}</span>
          <span class="sr-text">{{ m.text }}</span>
        </div>
      </div>
      <div v-if="!files.length" class="empty">No results found.</div>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";

/* Stable fallback so the options/results watchers do not retrigger on {} churn. */
const EMPTY = {};

const self = new Vue({
  data() {
    /* The active search tab is owned by vscode.vue; seed the fields from it. */
    const editor = this.$parent?.activeSearchEditor || {};
    const o = editor.options || {};
    return {
      draftQuery: editor.query || '',
      draftCase: !!o.caseSensitive,
      draftWord: !!o.wholeWord,
      draftRegex: !!o.regex,
      draftInclude: o.include || '',
      draftExclude: o.exclude || '',
    };
  },

  computed: {
    /* Identity of the active search tab; swapping tabs reloads the fields
       below (this replaces the `:key` the parent used to remount us with). */
    editorId() {
      return this.$parent?.activeSearchEditor?.id ?? '';
    },
    query() {
      return this.$parent?.activeSearchEditor?.query ?? '';
    },
    options() {
      return this.$parent?.activeSearchEditor?.options ?? EMPTY;
    },
    results() {
      return this.$parent?.activeSearchEditor?.results ?? EMPTY;
    },
    files() {
      return (this.results && this.results.files) || [];
    },
    resultSummary() {
      const r = this.results || {};
      const total = Number(r.total) || 0;
      const files = Number(r.fileCount) || 0;
      return `${total} result${total === 1 ? '' : 's'} - ${files} file${files === 1 ? '' : 's'}`;
    },
  },

  watch: {
    /* Switching to another search-editor tab: adopt its query/options. */
    editorId() { this.resetDrafts(); },
    /* Parent replaced the tab's query/options (restore, sidebar sync). */
    query(next) { this.draftQuery = next || ''; },
    options(next) {
      const o = next || {};
      this.draftCase = !!o.caseSensitive;
      this.draftWord = !!o.wholeWord;
      this.draftRegex = !!o.regex;
      this.draftInclude = o.include || '';
      this.draftExclude = o.exclude || '';
    },
  },

  methods: {
    /* Seed the draft fields from the active tab (initial mount + tab switch). */
    resetDrafts() {
      const editor = this.$parent?.activeSearchEditor || {};
      const o = editor.options || {};
      this.draftQuery = editor.query || '';
      this.draftCase = !!o.caseSensitive;
      this.draftWord = !!o.wholeWord;
      this.draftRegex = !!o.regex;
      this.draftInclude = o.include || '';
      this.draftExclude = o.exclude || '';
    },
    /* Toggling a search option re-runs this editor's search immediately. */
    toggle(key) {
      if (key === 'caseSensitive') this.draftCase = !this.draftCase;
      else if (key === 'wholeWord') this.draftWord = !this.draftWord;
      else if (key === 'regex') this.draftRegex = !this.draftRegex;
      this.run();
    },
    /* Enter in any field re-runs this editor's search: adopt the edited
       query/filters into the tab, then let vscode.vue run that tab's query. */
    run() {
      const q = String(this.draftQuery || '').trim();
      if (!q) return;
      const p = this.$parent;
      const ed = p?.activeSearchEditor;
      if (!ed) return;
      p.updateSearchEditor?.(ed.id, {
        query: q,
        options: {
          ...(this.options || {}),
          caseSensitive: this.draftCase,
          wholeWord: this.draftWord,
          regex: this.draftRegex,
          include: this.draftInclude,
          exclude: this.draftExclude,
        },
      });
      p.runSearchEditorQuery?.(ed.id);
    },
    /* A match row opens that file at the line (handled by vscode.vue). */
    openResult(filePath, line) {
      this.$parent?.openSearchResult?.(filePath, line);
    },
  },
});

const {
  draftQuery, draftCase, draftWord, draftRegex, draftInclude, draftExclude,
  files, resultSummary, toggle, run, openResult,
} = self.globals;
</script>

<style scoped>
/* ---------- Search editor body ---------- */
.search-editor { flex: 1; min-height: 0; display: flex; flex-direction: column; background: #1e1e1e; }
.se-header { flex: 0 0 auto; padding: 6px 14px 4px; }
.se-query-row { display: flex; align-items: center; gap: 4px; }
.se-query {
  flex: 1;
  min-width: 0;
  height: 26px;
  padding: 0 6px;
  background: #3c3c3c;
  border: 1px solid #3c3c3c;
  border-radius: 2px;
  outline: none;
  color: #cccccc;
  font: 13px/24px Menlo, Consolas, monospace;
}
.se-query:focus, .se-input:focus { border-color: #007fd4; }
.se-toggle {
  flex: none;
  height: 24px;
  min-width: 24px;
  padding: 0 4px;
  border: 1px solid transparent;
  border-radius: 3px;
  background: transparent;
  color: #cccccc;
  font: 12px/22px Menlo, Consolas, monospace;
  cursor: pointer;
}
.se-toggle:hover { background: #2a2d2e; }
.se-toggle.on { background: #04395e; border-color: #007fd4; color: #fff; }
.se-count {
  flex: none;
  height: 20px;
  min-width: 20px;
  padding: 0 5px;
  border-radius: 10px;
  background: #4d4d4d;
  color: #cccccc;
  font: 11px/20px Menlo, Consolas, monospace;
  text-align: center;
}
.se-label { margin: 8px 2px 2px; color: #858585; font-size: 11px; }
.se-input {
  width: 100%;
  height: 22px;
  padding: 0 6px;
  background: #3c3c3c;
  border: 1px solid #3c3c3c;
  border-radius: 2px;
  outline: none;
  color: #cccccc;
  font: 12px/20px Menlo, Consolas, monospace;
}
.se-body { flex: 1; min-height: 0; overflow: auto; padding: 8px 0; }
.se-summary { padding: 4px 16px 8px; color: #858585; font-size: 12px; }
.se-file { margin-bottom: 10px; }
.se-file-head { padding: 2px 16px; font: 12px/18px Menlo, Consolas, monospace; }
.se-file-name { color: #3794ff; text-decoration: underline; cursor: pointer; }
.se-match {
  display: flex; gap: 10px;
  padding: 0 16px 0 28px;
  font: 12px/18px Menlo, Consolas, monospace;
  color: #cccccc;
  cursor: pointer;
  white-space: nowrap;
  border-left: 2px solid transparent;
}
.se-match:hover { background: #2a2d2e; border-left-color: #3794ff; }
.sr-line { flex-shrink: 0; min-width: 28px; text-align: right; color: #858585; }
.sr-text { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; }
.empty { margin: auto; text-align: center; color: #858585; padding: 60px 20px; }
</style>
