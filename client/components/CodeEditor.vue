<template>
  <div class="plain-editor">
    <FilePathSelector
      :selected-path="path"
      :selected-deleted="selectedDeleted"
      :missing-paths="missingPaths"
      :external="self.$parent?.isExternalFile"
      @pick-file="pickFile($event)" />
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
import { autocompletion } from "@codemirror/autocomplete";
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
import { python } from "@codemirror/legacy-modes/mode/python";
import { shell } from "@codemirror/legacy-modes/mode/shell";
import { leanMode } from "../js/codemirror-lean.js";
import { leanLatexCompletionSource } from "../js/leanLatexHints.js";
import { VSCodeSearchPanel, registerSearchView, unregisterSearchView } from "../js/findHistory.js";

/* Stable fallback so prop-less computed reads don't churn child props. */
const EMPTY = {};

/* Language by file extension. .vue is highlighted as HTML (Markup + embedded
   <script>/<style>), .py/.sh/.lean via CodeMirror StreamLanguage modes. */
const leanLanguage = StreamLanguage.define(leanMode);
const pythonLanguage = StreamLanguage.define(python);
const shellLanguage = StreamLanguage.define(shell);

function isLeanPath(path) {
  return String(path || '').toLowerCase().endsWith('.lean');
}

function languageFor(path) {
  const p = String(path || '').toLowerCase();
  if (p.endsWith('.vue')) return html();
  if (isLeanPath(p)) return leanLanguage;
  if (p.endsWith('.js') || p.endsWith('.mjs') || p.endsWith('.cjs')) return javascript();
  if (p.endsWith('.py')) return pythonLanguage;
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
  // The Find/Replace widget itself is a custom VSCode-style panel
  // (see js/findHistory.js); this theme only styles the match highlights.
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
  computed: {
    /* Editor content and breadcrumb context are owned by vscode.vue. */
    text() {
      return this.$parent?.plainText ?? '';
    },
    path() {
      return this.$parent?.selected?.path ?? '';
    },
    caret() {
      return this.$parent?.plainCaret ?? null;
    },
    readonly() {
      return this.$parent?.readOnly !== false || this.$parent.isExternalFile ||
        !!this.$parent.selected?.staged || this.selectedDeleted;
    },
    selectedDeleted() {
      return this.$parent?.selectedDeleted ?? false;
    },
    missingPaths() {
      return this.$parent?.missingPaths ?? EMPTY;
    },
  },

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
    /* File switch: swap the language/lean hints while keeping the same editor instance. */
    path() {
      if (!this._view) return;
      this._view.dispatch({
        effects: [
          this._lang.reconfigure(languageFor(this.path)),
          this._leanHints.reconfigure(this.leanHintExtensions(this.path)),
        ],
      });
    },
    /* Switching between a worktree file and an external read-only file. */
    readonly() {
      if (!this._view || !this._ro) return;
      this._view.dispatch({ effects: this._ro.reconfigure(this.readonlyExtensions()) });
    },
    /* Parent asked to focus/place the caret (load, tab switch, save, reveal line). */
    caret(req) {
      if (!this._view || !req) return;
      this.$nextTick(() => this.applyCaret(req));
    },
  },

  mounted() {
    this._lang = new Compartment();
    this._ro = new Compartment();
    this._leanHints = new Compartment();
    const extensions = [
      lineNumbers(),
      history(),
      drawSelection(),
      highlightSpecialChars(),
      bracketMatching({ brackets: "()[]{}⟨⟩" }),
      indentOnInput(),
      highlightSelectionMatches(),
      search({ top: true, createPanel: (view) => new VSCodeSearchPanel(view) }),
      this._lang.of(languageFor(this.path)),
      this._ro.of(this.readonlyExtensions()),
      this._leanHints.of(this.leanHintExtensions(this.path)),
      syntaxHighlighting(vscodeHighlight),
      syntaxHighlighting(defaultHighlightStyle, { fallback: true }),
      vscodeTheme,
      EditorState.allowMultipleSelections.of(true),
      keymap.of([
        { key: "Mod-Shift-Enter", run: view => {
          const panel = this.$parent?.TerminalPanel;
          if (!isLeanPath(this.path) || !panel?.enabled || this.readonly) return false;
          const { from, to } = view.state.selection.main;
          panel.openDebugConsole(view.state.sliceDoc(from, to));
          return true;
        } },
        // Ctrl+D (Mod-d) deletes the line at the caret. Listed before
        // searchKeymap so it takes precedence over the default Mod-d
        // "select next occurrence" binding (VSCode uses Ctrl+Shift+K for this).
        { key: "Mod-d", run: deleteLine },
        ...defaultKeymap, ...historyKeymap, ...searchKeymap, indentWithTab,
      ]),
      EditorView.updateListener.of((update) => {
        if (update.docChanged && !this._syncing) {
          this.onPlainInput(update.state.doc.toString());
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
    // The Find panel counts and walks matches through the page-wide registry
    // (findHistory.js); without this the widget reports "No results" even
    // though CodeMirror's own highlighter finds matches in this view.
    registerSearchView(this._view);
    if (this.caret) this.applyCaret(this.caret);
  },

  unmounted() {
    if (this._view) {
      unregisterSearchView(this._view);
      this._view.destroy();
      this._view = null;
    }
  },

  methods: {
    /* CodeMirror read-only configuration for external (non-repo) files. */
    readonlyExtensions() {
      return this.readonly
        ? [EditorState.readOnly.of(true), EditorView.editable.of(false),
           EditorState.changeFilter.of(() => !!this._syncing)]
        : [];
    },
    leanHintExtensions(path) {
      return isLeanPath(path)
        ? [autocompletion({ override: [leanLatexCompletionSource()] })]
        : [];
    },
    applyCaret(req) {
      if (!this._view || !req) return;
      const len = this._view.state.doc.length;
      const from = Math.max(0, Math.min(req.offset || 0, len));
      const to = Math.max(from, Math.min(req.end == null ? from : req.end, len));
      this._view.dispatch({ selection: { anchor: from, head: to }, scrollIntoView: true });
      this._view.focus();
      this.reportCursor(this._view.state);
    },
    /* Breadcrumb dropdown picked another file: open it in the parent. */
    pickFile(path) {
      this.$parent?.pickPathFile?.(path);
    },
    /* Edited text and caret position are state owned by vscode.vue. */
    onPlainInput(value) {
      if (this.readonly) return;
      const p = this.$parent;
      if (p) p.plainText = value;
    },
    onEditorCursor({ offset, from, to, line, col }) {
      const p = this.$parent;
      if (!p) return;
      p.cursorOffset = offset;
      p.cursorSelectionEnd = to;
      p.cursorLine = line;
      p.cursorCol = col;
      p.rememberPlainCursor?.(offset, to);
    },
    reportCursor(state) {
      const main = state.selection.main;
      const line = state.doc.lineAt(main.head);
      this.onEditorCursor({
        offset: main.head,
        from: main.from,
        to: main.to,
        line: line.number,
        col: main.head - line.from + 1,
      });
    },
  },
});

const { path, readonly, selectedDeleted, missingPaths, applyCaret, reportCursor, pickFile } = self.globals;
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
