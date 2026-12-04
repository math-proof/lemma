<template>
  <div class="plain-editor">
    <FilePathSelector
      :selected-path="path"
      :selected-deleted="selectedDeleted"
      :missing-paths="missingPaths"
      @pick-file="$emit('pick-file', $event)" />
    <div class="cm-host"></div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import FilePathSelector from "./FilePathSelector.vue";
import { EditorState, Compartment } from "@codemirror/state";
import {
  EditorView, lineNumbers, keymap, drawSelection, highlightSpecialChars,
} from "@codemirror/view";
import { defaultKeymap, history, historyKeymap, indentWithTab, deleteLine } from "@codemirror/commands";
import {
  bracketMatching, indentOnInput, StreamLanguage,
  syntaxHighlighting, HighlightStyle, defaultHighlightStyle,
} from "@codemirror/language";
import { search, searchKeymap, highlightSelectionMatches } from "@codemirror/search";
import { tags as t } from "@lezer/highlight";
import { javascript } from "@codemirror/lang-javascript";
import { html } from "@codemirror/lang-html";
import { sql } from "@codemirror/lang-sql";
import { markdown } from "@codemirror/lang-markdown";
import { shell } from "@codemirror/legacy-modes/mode/shell";
import { leanMode } from "../js/codemirror-lean.js";

const props = defineProps({
  text: String,
  path: String,
  // { offset, end, nonce } — parent-driven caret/focus request.
  caret: Object,
  // Breadcrumb context (the path bar lives inside this editor).
  selectedDeleted: Boolean,
  missingPaths: { type: Object, default: () => ({}) },
});
const emit = defineEmits(['input', 'cursor', 'pick-file']);

/* Language by file extension. .vue is highlighted as HTML (Markup + embedded
   <script>/<style>), .sh/.lean via CodeMirror StreamLanguage modes. */
const leanLanguage = StreamLanguage.define(leanMode);
const shellLanguage = StreamLanguage.define(shell);

function languageFor(path) {
  const p = String(path || '').toLowerCase();
  if (p.endsWith('.vue')) return html();
  if (p.endsWith('.lean')) return leanLanguage;
  if (p.endsWith('.js') || p.endsWith('.mjs') || p.endsWith('.cjs')) return javascript();
  if (p.endsWith('.sh') || p.endsWith('.bash')) return shellLanguage;
  if (p.endsWith('.sql')) return sql();
  if (p.endsWith('.md') || p.endsWith('.markdown')) return markdown();
  return [];
}

/* VSCode Dark+ palette. */
const vscodeTheme = EditorView.theme({
  '&': {
    backgroundColor: '#1e1e1e',
    color: '#d4d4d4',
    height: '100%',
    fontSize: '13px',
  },
  '.cm-scroller': {
    fontFamily: '"Menlo", "Consolas", monospace',
    lineHeight: '1.6',
    overflow: 'auto',
  },
  '.cm-content': { caretColor: '#aeafad' },
  '.cm-cursor, .cm-dropCursor': { borderLeftColor: '#aeafad' },
  '.cm-gutters': {
    backgroundColor: '#1e1e1e',
    color: '#858585',
    border: 'none',
    borderRight: '1px solid #2d2d2d',
  },
  '.cm-activeLine': { backgroundColor: 'transparent' },
  '.cm-activeLineGutter': { backgroundColor: 'transparent', color: '#c6c6c6' },
  '&.cm-focused .cm-selectionBackground, .cm-selectionBackground, .cm-content ::selection': {
    backgroundColor: '#264f78',
  },
  '.cm-selectionMatch': { backgroundColor: 'rgba(173, 214, 255, 0.15)' },
  // In-file Find/Replace panel (VSCode dark colors).
  '.cm-panels': {
    backgroundColor: '#252526',
    color: '#cccccc',
    borderBottom: '1px solid #3c3c3c',
    fontFamily: '-apple-system, BlinkMacSystemFont, "Segoe UI", system-ui, sans-serif',
    fontSize: '12px',
  },
  '.cm-panels.cm-panels-top': { borderBottom: '1px solid #3c3c3c' },
  '.cm-search.cm-panel': { padding: '6px 28px 6px 8px' },
  '.cm-search input': {
    height: '24px',
    boxSizing: 'border-box',
    padding: '2px 6px',
    border: '1px solid #3c3c3c',
    borderRadius: '2px',
    backgroundColor: '#313131',
    color: '#cccccc',
    fontSize: '12px',
    outline: 'none',
  },
  '.cm-search input:focus': { borderColor: '#007fd4' },
  '.cm-search input[type="checkbox"]': {
    width: '13px', height: '13px', padding: 0, accentColor: '#007fd4',
    verticalAlign: 'middle',
  },
  '.cm-search button': {
    height: '24px',
    padding: '0 8px',
    border: '1px solid #3c3c3c',
    borderRadius: '2px',
    backgroundColor: '#3c3c3c',
    color: '#cccccc',
    fontSize: '11px',
    cursor: 'pointer',
  },
  '.cm-search button:hover': { backgroundColor: '#4a4a4a' },
  '.cm-search label': { color: '#cccccc', fontSize: '11px' },
  '.cm-search [name="close"]': {
    top: '4px !important', right: '6px !important',
    width: '20px', height: '20px',
    backgroundColor: 'transparent !important',
    border: 'none !important', color: '#cccccc',
    fontSize: '16px', lineHeight: '20px', cursor: 'pointer',
  },
  '.cm-searchMatch': { backgroundColor: 'rgba(234, 92, 0, 0.33)' },
  '.cm-searchMatch-selected': {
    backgroundColor: 'rgba(0, 127, 212, 0.55)',
    outline: '1px solid #007fd4',
  },
  '.cm-matchingBracket, &.cm-focused .cm-matchingBracket': {
    backgroundColor: 'rgba(0, 100, 0, 0.35)',
    outline: '1px solid #888',
  },
}, { dark: true });

const vscodeHighlight = HighlightStyle.define([
  { tag: t.keyword, color: '#569cd6' },
  { tag: [t.controlKeyword, t.moduleKeyword], color: '#c586c0' },
  { tag: [t.string, t.special(t.string), t.regexp], color: '#ce9178' },
  { tag: [t.number, t.bool, t.null], color: '#b5cea8' },
  { tag: [t.comment, t.lineComment, t.blockComment], color: '#6a9955', fontStyle: 'italic' },
  { tag: [t.typeName, t.className, t.namespace], color: '#4ec9b0' },
  { tag: [t.function(t.variableName), t.function(t.propertyName), t.labelName], color: '#dcdcaa' },
  { tag: [t.propertyName, t.attributeName], color: '#9cdcfe' },
  /* Lean builtins + tactics (`intro`, `have`, `refine`, `simp`, `exact`, …)
     are emitted by leanMode as `builtin` → variableName.standard. */
  { tag: t.standard(t.variableName), color: '#c586c0' },
  { tag: t.variableName, color: '#9cdcfe' },
  { tag: t.tagName, color: '#569cd6' },
  { tag: [t.operator, t.punctuation, t.bracket, t.separator], color: '#d4d4d4' },
  { tag: [t.meta, t.annotation], color: '#d7ba7d' },
  { tag: t.heading, color: '#569cd6', fontWeight: 'bold' },
  { tag: t.link, color: '#4fc1ff', textDecoration: 'underline' },
  { tag: t.emphasis, fontStyle: 'italic' },
  { tag: t.strong, fontWeight: 'bold' },
  { tag: t.quote, color: '#6a9955' },
]);

const self = new Vue({
  props,

  watch: {
    /* Parent replaced the document (file switch / disk load). */
    text(next) {
      if (!this._view) return;
      const cur = this._view.state.doc.toString();
      if (next === cur) return;
      this._syncing = true;
      this._view.dispatch({ changes: { from: 0, to: cur.length, insert: next || '' } });
      this._syncing = false;
    },
    /* File switch: swap the language while keeping the same editor instance. */
    path() {
      if (!this._view) return;
      this._view.dispatch({ effects: this._lang.reconfigure(languageFor(this.path)) });
    },
    /* Parent asked to focus/place the caret (load, tab switch, save, reveal line). */
    caret(req) {
      if (!this._view || !req) return;
      this.$nextTick(() => this.applyCaret(req));
    },
  },

  mounted() {
    this._lang = new Compartment();
    const extensions = [
      lineNumbers(),
      history(),
      drawSelection(),
      highlightSpecialChars(),
      bracketMatching(),
      indentOnInput(),
      highlightSelectionMatches(),
      search({ top: true }),
      this._lang.of(languageFor(this.path)),
      syntaxHighlighting(vscodeHighlight),
      syntaxHighlighting(defaultHighlightStyle, { fallback: true }),
      vscodeTheme,
      EditorState.allowMultipleSelections.of(true),
      keymap.of([
        // Ctrl+D (Mod-d) deletes the line at the caret. Listed before
        // searchKeymap so it takes precedence over the default Mod-d
        // "select next occurrence" binding (VSCode uses Ctrl+Shift+K for this).
        { key: "Mod-d", run: deleteLine },
        ...defaultKeymap, ...historyKeymap, ...searchKeymap, indentWithTab,
      ]),
      EditorView.updateListener.of((update) => {
        if (update.docChanged && !this._syncing) {
          emit('input', update.state.doc.toString());
        }
        if (update.docChanged || update.selectionSet || update.focusChanged) {
          this.reportCursor(update.state);
        }
      }),
    ];
    this._view = new EditorView({
      state: EditorState.create({ doc: this.text || '', extensions }),
      parent: this.$el.querySelector('.cm-host'),
    });
    if (this.caret) this.applyCaret(this.caret);
  },

  unmounted() {
    if (this._view) { this._view.destroy(); this._view = null; }
  },

  methods: {
    applyCaret(req) {
      if (!this._view || !req) return;
      const len = this._view.state.doc.length;
      const from = Math.max(0, Math.min(req.offset || 0, len));
      const to = Math.max(from, Math.min(req.end == null ? from : req.end, len));
      this._view.dispatch({ selection: { anchor: from, head: to }, scrollIntoView: true });
      this._view.focus();
      this.reportCursor(this._view.state);
    },
    reportCursor(state) {
      const main = state.selection.main;
      const line = state.doc.lineAt(main.head);
      emit('cursor', {
        offset: main.head,
        from: main.from,
        to: main.to,
        line: line.number,
        col: main.head - line.from + 1,
      });
    },
  },
});

const { applyCaret, reportCursor } = self.globals;
</script>

<style scoped>
.plain-editor {
  flex: 1; min-height: 0; display: flex; flex-direction: column; overflow: hidden;
  background: #1e1e1e; color: #d4d4d4;
}
.cm-host {
  flex: 1;
  min-width: 0;
  height: 100%;
  overflow: hidden;
}
.cm-host :deep(.cm-editor) { height: 100%; }
</style>
