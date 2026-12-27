<template>
  <div class="git-diff-editor">
    <FilePathSelector
      :selected-path="selectedPath"
      :selected-deleted="selectedDeleted"
      :missing-paths="missingPaths"
      @pick-file="pickFile($event)" />

    <div v-if="loading" class="empty">loading…</div>
    <div v-else-if="binary" class="empty">Binary file — diff not shown.</div>
    <div v-else-if="!rows || !rows.length" class="empty">
      No {{ staged ? 'staged' : 'working tree' }} changes in this file.
    </div>

    <div v-else class="d2h-split" @mouseleave="onDiffLeave">
      <!-- left comparison side (HEAD / Index) -->
      <div class="d2h-pane left" :style="{ flexGrow: leftPanePct }" @scroll="syncScroll($event)">
        <table class="d2h" cellspacing="0" cellpadding="0">
        <colgroup>
          <col class="col-old-ln"><col class="col-old"><col class="col-act">
        </colgroup>
        <tbody>
          <template v-for="(item, i) in rows">
            <tr v-if="item.type === 'row'" :key="'l' + i" :class="['row-' + displayKind(item), { 'row-reverted': isReverted(item.gIdx) }]"
                @mouseenter="onBlockHover(item)">
              <td class="ln old" :class="{ empty: !item.row.left }">{{ item.row.left ? item.row.left.no : '' }}</td>
              <td class="code old" :class="[displayKind(item), { empty: !item.row.left }]"><template v-if="intraSegments(item, 'left')"><span v-for="(s, si) in intraSegments(item, 'left')" :key="si" :class="{ 'intra-del': s.changed }">{{ s.text }}</span></template><template v-else>{{ item.row.left ? item.row.left.text : '' }}</template></td>
              <td class="act-cell" :class="{ 'has-actions': isBlockStart(i) && item.gIdx === shownBlockGIdx }">
                <div v-if="canEditRight && isBlockStart(i) && item.gIdx === shownBlockGIdx" class="blk-actions"
                     :style="{ top: (50 + (blockLen(i) - 1) * 50) + '%' }">
                  <button class="blk-btn" title="Revert Block" @mousedown.prevent @click.stop="revertBlock">
                    <svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 8h9"/><path d="M9 5l3 3-3 3"/></svg>
                  </button>
                  <button class="blk-btn" title="Stage Block" @mousedown.prevent @click.stop="stageBlock()">
                    <svg viewBox="0 0 16 16" width="12" height="12" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M8 3v10"/><path d="M3 8h10"/></svg>
                  </button>
                </div>
              </td>
            </tr>
            <tr v-else :key="'lf' + i" class="row-fold"
                :title="item.expanded ? 'Double click to collapse' : 'Double click to unfold'"
                @dblclick="foldToggle(item.key)">
              <td colspan="3" class="fold-cell">
                <button class="fold-toggle"
                        :title="item.expanded ? 'Fold Unchanged Region' : 'Show Unchanged Region'"
                        @click.stop="foldToggle(item.key)">
                  <svg v-if="item.expanded" viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                    <path d="M4 3.2l4 4 4-4"/><path d="M4 12.8l4-4 4 4"/>
                  </svg>
                  <svg v-else viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                    <path d="M4 6.2l4-4 4 4"/><path d="M4 9.8l4 4 4-4"/>
                  </svg>
                </button>
                <span class="fold-label">{{ item.expanded ? (item.count + ' lines') : (item.count + ' hidden lines') }}</span>
              </td>
            </tr>
          </template>
        </tbody>
        </table>
      </div>

      <!-- draggable splitter between the two comparison views -->
      <div class="d2h-splitter" :class="{ resizing }" @mousedown="startResize"></div>

      <!-- right comparison side (Working Tree) -->
      <div class="d2h-pane right" :style="{ flexGrow: 100 - leftPanePct }" @scroll="syncScroll($event)">
        <table class="d2h" cellspacing="0" cellpadding="0">
        <colgroup>
          <col class="col-new-ln"><col class="col-new">
        </colgroup>
        <tbody>
          <template v-for="(item, i) in rows">
            <tr v-if="item.type === 'row'" :key="'r' + i" :class="['row-' + displayKind(item), { 'row-reverted': isReverted(item.gIdx), 'row-draft-del': !hasRightCell(item) && displayKind(item) !== 'del' }]"
                @mouseenter="onBlockHover(item)">
              <td class="ln new" :class="{ empty: !hasRightCell(item) }">{{ hasRightCell(item) && item.row.right ? item.row.right.no : '' }}</td>
              <td class="code new" :class="[displayKind(item), { empty: !hasRightCell(item), 'text-sel': inSel(item.gIdx), 'block-reverted': isReverted(item.gIdx) }]"
                  :contenteditable="canEditRight && hasRightCell(item)"
                  :data-row-idx="item.gIdx"
                  spellcheck="false"
                  @focus="onRightFocus(item)"
                  @blur="onRightBlur"
                  @mousedown="clearSelection()"
                  @click="onRightCursor(item)"
                  @keyup="onRightCursor(item)"
                  @input="onRightInput(item, $event)"><template v-if="!hasEdit(item.gIdx) && intraSegments(item, 'right')"><span v-for="(s, si) in intraSegments(item, 'right')" :key="si" :class="{ 'intra-add': s.changed }">{{ s.text }}</span></template><template v-else>{{ hasEdit(item.gIdx) ? (edits[item.gIdx] == null ? '' : edits[item.gIdx]) : (item.row.right ? item.row.right.text : '') }}</template></td>
            </tr>
            <tr v-else :key="'rf' + i" class="row-fold"
                :title="item.expanded ? 'Double click to collapse' : 'Double click to unfold'"
                @dblclick="foldToggle(item.key)">
              <td colspan="2" class="fold-cell">
                <button class="fold-toggle"
                        :title="item.expanded ? 'Fold Unchanged Region' : 'Show Unchanged Region'"
                        @click.stop="foldToggle(item.key)">
                  <svg v-if="item.expanded" viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                    <path d="M4 3.2l4 4 4-4"/><path d="M4 12.8l4-4 4 4"/>
                  </svg>
                  <svg v-else viewBox="0 0 16 16" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
                    <path d="M4 6.2l4-4 4 4"/><path d="M4 9.8l4 4 4-4"/>
                  </svg>
                </button>
                <span class="fold-label">{{ item.expanded ? (item.count + ' lines') : (item.count + ' hidden lines') }}</span>
              </td>
            </tr>
          </template>
        </tbody>
        </table>
      </div>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import axios from "axios";
import { pinPreviewTab } from "../js/editorTabs.js";
import { applyBlockRevert } from "../js/diffDraft.js";
import FilePathSelector from "./FilePathSelector.vue";

/* Stable fallback so prop-less computed reads don't churn child props. */
const EMPTY = {};

const self = new Vue({
  data() {
    return {
      resizing: false,
      activeBlockGIdx: null,
      hoveredBlockGIdx: null,
      revertedRows: {},      // gIdx -> true for rows reverted in the current draft
    };
  },

  computed: {
    /* Diff rows/edits and file context are owned by vscode.vue. */
    rows() {
      return this.$parent?.viewRows ?? [];
    },
    edits() {
      return this.$parent?.edits ?? EMPTY;
    },
    selRange() {
      return this.$parent?.rightSelRange ?? null;
    },
    leftPanePct() {
      return this.$parent?.leftPanePct ?? 50;
    },
    canEditRight() {
      return this.$parent?.canEditRight ?? false;
    },
    selectedPath() {
      return this.$parent?.selected?.path ?? '';
    },
    selectedDeleted() {
      return this.$parent?.selectedDeleted ?? false;
    },
    missingPaths() {
      return this.$parent?.missingPaths ?? EMPTY;
    },
    loading() {
      return this.$parent?.diffLoading ?? false;
    },
    binary() {
      return !!this.$parent?.diff?.binary;
    },
    staged() {
      return !!this.$parent?.selected?.staged;
    },
    shownBlockGIdx() {
      const gIdx = this.hoveredBlockGIdx != null ? this.hoveredBlockGIdx : this.activeBlockGIdx;
      if (gIdx == null) return null;
      const item = (this.rows || []).find((r) => r.type === 'row' && r.gIdx === gIdx);
      return this.isActiveChange(item) ? gIdx : null;
    },
  },

  watch: {
    /* A fold toggle re-renders the table; re-paint saved edits into the fresh
       cells (the focused cell is skipped so the caret doesn't jump). */
    rows() {
      this._intraCache = {};
      this.reapplyEdits();
    },
    edits: {
      deep: true,
      handler(edits) {
        // The parent replaces edits with {} after load/save/close. Fold
        // toggles only change `rows`, so they preserve the revert mask.
        if (!edits || Object.keys(edits).length === 0) {
          this.revertedRows = {};
          this.activeBlockGIdx = null;
          this.hoveredBlockGIdx = null;
        }
        this.reapplyEdits();
      },
    },
  },

  methods: {
    /* Breadcrumb picks reach the editor state that vscode.vue owns; the
       block action handlers themselves live here. */
    pickFile(path) {
      this.$parent?.pickPathFile?.(path);
    },
    stageBlock() {
      if (!this.canEditRight) return;
      const p = this.$parent;
      const f = p?.selectedEntry;
      if (f) p?.SourceControl?.stageFile?.(f);
    },
    foldToggle(key) {
      const p = this.$parent;
      if (!p) return;
      p.expandedFolds = { ...p.expandedFolds, [key]: !p.expandedFolds[key] };
    },
    clearSelection() {
      this.$parent?.clearRightSelection?.();
    },
    isReverted(gIdx) {
      return gIdx != null && Object.prototype.hasOwnProperty.call(this.revertedRows || {}, gIdx);
    },
    /* Reverted rows stay in `rows` for save serialization, but are displayed
       as unchanged context and no longer belong to an actionable diff block. */
    displayKind(item) {
      if (!item || item.type !== 'row') return 'context';
      return this.isReverted(item.gIdx) ? 'context' : item.row.kind;
    },
    isActiveChange(item) {
      return !!item && item.type === 'row' && item.row.kind !== 'context' && !this.isReverted(item.gIdx);
    },
    blockStartFor(item) {
      const rows = this.rows || [];
      if (!this.isActiveChange(item)) return null;
      let viewIndex = rows.indexOf(item);
      if (viewIndex < 0) viewIndex = rows.findIndex((r) => r.type === 'row' && r.gIdx === item.gIdx);
      if (viewIndex < 0) return item.gIdx;
      let start = item.gIdx;
      for (let i = viewIndex - 1; i >= 0; i--) {
        const prev = rows[i];
        if (!this.isActiveChange(prev)) break;
        start = prev.gIdx;
      }
      return start;
    },
    /* Inclusive gIdx range of the actionable change block containing gIdx. */
    blockRangeFor(gIdx) {
      const items = this.rows || [];
      let viewIndex = items.findIndex((r) => r.type === 'row' && r.gIdx === gIdx);
      if (viewIndex < 0) return null;
      const start = this.blockStartFor(items[viewIndex]);
      if (start == null) return null;
      viewIndex = items.findIndex((r) => r.type === 'row' && r.gIdx === start);
      let end = start;
      for (let i = viewIndex; i < items.length && this.isActiveChange(items[i]); i++) {
        end = items[i].gIdx;
      }
      return { start, end };
    },
    revertBlock() {
      if (!this.canEditRight) return;
      const range = this.blockRangeFor(this.shownBlockGIdx);
      if (!range) return;
      const next = { ...this.revertedRows };
      for (let i = range.start; i <= range.end; i++) next[i] = true;
      this.revertedRows = next;
      this.activeBlockGIdx = null;
      this.hoveredBlockGIdx = null;
      /* Also drop the block from the unsaved draft (editor state lives on the
         parent: diff rows, per-cell edits, the pinned preview tab). */
      const p = this.$parent;
      if (!p || !p.selected || p.selected.staged) return;
      const draft = applyBlockRevert(p.diff && p.diff.rows, p.edits, range);
      if (!draft) return;
      p.previewTab = pinPreviewTab(p.previewTab, p.selected);
      p.edits = draft;
      p.showNotice?.('Block reverted in editor — save to write it to disk.', 'ok');
    },
    onRightInput(item, event) {
      if (!this.canEditRight) return;
      if (this.isReverted(item.gIdx)) {
        const next = { ...this.revertedRows };
        delete next[item.gIdx];
        this.revertedRows = next;
      }
      const p = this.$parent;
      if (!p) return;
      p.clearRightSelection?.();
      p.previewTab = pinPreviewTab(p.previewTab, p.selected);
      p.edits[item.gIdx] = event.target.innerText;
    },
    onBlockHover(item) {
      this.hoveredBlockGIdx = this.blockStartFor(item);
    },
    onDiffLeave(event) {
      // Moving into the absolutely positioned action group can briefly leave
      // the table row; keep the hover while the pointer remains inside it.
      const related = event?.relatedTarget;
      if (related && related.closest && related.closest('.blk-actions')) return;
      this.hoveredBlockGIdx = null;
    },
    onRightFocus(item) {
      this.activeBlockGIdx = this.blockStartFor(item);
    },
    onRightBlur() {
      setTimeout(() => {
        const el = document.activeElement;
        if (!(el && el.matches && el.matches('td.code.new[contenteditable="true"]'))) {
          this.activeBlockGIdx = null;
        }
      }, 0);
    },
    onRightCursor(item) {
      const r = item && item.row && item.row.right;
      const line = r && r.no != null ? r.no : null;
      let col = null;
      const sel = window.getSelection();
      if (sel && sel.rangeCount) {
        const node = sel.anchorNode;
        if (node && node.nodeType === 3) col = sel.anchorOffset + 1;
        else if (node && node.nodeType === 1) col = (sel.anchorOffset || 0) + 1;
      }
      const p = this.$parent;
      if (!p) return;
      if (line != null) p.cursorLine = line;
      if (col != null) p.cursorCol = col;
    },
    /* First row of a contiguous, non-reverted change block — shows the actions. */
    isBlockStart(i) {
      const items = this.rows || [];
      const it = items[i];
      if (!this.isActiveChange(it)) return false;
      const prev = items[i - 1];
      return !this.isActiveChange(prev);
    },
    /* Number of rows in the active change block starting at view index i.
       Reverted rows and folds terminate the actionable block. */
    blockLen(i) {
      const items = this.rows || [];
      let n = 0;
      for (let j = i; j < items.length; j++) {
        if (!this.isActiveChange(items[j])) break;
        n++;
      }
      return n;
    },
    /* gIdx of the rows painted with the cross-row selection class. */
    inSel(gIdx) {
      const r = this.selRange;
      return !!r && gIdx >= r.lo && gIdx <= r.hi;
    },
    /* Keep the two comparison panes vertically in step (horizontal stays free). */
    syncScroll(e) {
      const el = e.target;
      const panes = el.parentElement ? el.parentElement.querySelectorAll('.d2h-pane') : [];
      const other = panes[0] === el ? panes[1] : (panes[1] === el ? panes[0] : null);
      if (other && Math.abs(other.scrollTop - el.scrollTop) > 0.5) other.scrollTop = el.scrollTop;
    },
    /* Drag the splitter between the two comparison views to change their widths. */
    startResize(e) {
      e.preventDefault();
      this.resizing = true;
      const splitEl = this.$el;
      const move = (ev) => {
        if (!splitEl) return;
        const r = splitEl.getBoundingClientRect();
        let pct = ((ev.clientX - r.left) / r.width) * 100;
        pct = Math.max(20, Math.min(80, pct));
        if (this.$parent) this.$parent.leftPanePct = pct;
      };
      const up = () => {
        this.resizing = false;
        window.removeEventListener('mousemove', move);
        window.removeEventListener('mouseup', up);
      };
      window.addEventListener('mousemove', move);
      window.addEventListener('mouseup', up);
    },
    /* Word-level diff for a modified row pair: like VSCode, highlight only the
       replaced words inside the line instead of tinting the whole text. */
    intraSegments(item, side) {
      if (!item || !item.row || this.displayKind(item) !== 'mod' || !item.row.left || !item.row.right) return null;
      const key = item.gIdx + ':' + side;
      if (!this._intraCache) this._intraCache = {};
      if (this._intraCache[key] !== undefined) return this._intraCache[key];
      const seg = this.wordDiff(item.row.left.text, item.row.right.text);
      this._intraCache[key] = seg ? seg[side] : null;
      return this._intraCache[key];
    },
    /* Token LCS → per-side [{ text, changed }] runs. */
    wordDiff(a, b) {
      const tok = (s) => String(s || '').match(/\s+|[A-Za-z0-9_]+|[^\sA-Za-z0-9_]/g) || [];
      const A = tok(a);
      const B = tok(b);
      const n = A.length;
      const m = B.length;
      if (n * m > 250000) return null; // too large: fall back to the whole-line tint
      const dp = Array.from({ length: n + 1 }, () => new Uint16Array(m + 1));
      for (let i = n - 1; i >= 0; i--) {
        for (let j = m - 1; j >= 0; j--) {
          dp[i][j] = A[i] === B[j] ? dp[i + 1][j + 1] + 1 : Math.max(dp[i + 1][j], dp[i][j + 1]);
        }
      }
      const keepA = new Array(n).fill(false);
      const keepB = new Array(m).fill(false);
      let i = 0;
      let j = 0;
      while (i < n && j < m) {
        if (A[i] === B[j]) { keepA[i++] = true; keepB[j++] = true; }
        else if (dp[i + 1][j] >= dp[i][j + 1]) i++;
        else j++;
      }
      const segs = (T, keep) => {
        const out = [];
        for (let k = 0; k < T.length; k++) {
          const changed = !keep[k];
          const last = out[out.length - 1];
          if (last && last.changed === changed) last.text += T[k];
          else out.push({ text: T[k], changed });
        }
        return out;
      };
      return { left: segs(A, keepA), right: segs(B, keepB) };
    },
    hasEdit(gIdx) {
      return Object.prototype.hasOwnProperty.call(this.edits || {}, gIdx);
    },
    /* A right-side row the user removed in the current draft (edits[gIdx] ===
       null). It is omitted from the file on save and must render as a deletion,
       not as an empty editable line — otherwise deleting a blank line is
       invisible (the cell was already empty). */
    isDraftDeleted(item) {
      return !!item && item.type === 'row' && this.hasEdit(item.gIdx) && this.edits[item.gIdx] === null;
    },
    hasRightCell(item) {
      if (this.isDraftDeleted(item)) return false;
      return !!item?.row?.right || (this.hasEdit(item?.gIdx) && this.edits[item.gIdx] !== null);
    },
    /* After a fold toggle or block revert re-renders the table, re-paint saved
       edits into the DOM cells. The focused cell is skipped so the caret doesn't jump. */
    reapplyEdits() {
      this.$nextTick(() => {
        const root = this.$el || document;
        const cells = root.querySelectorAll('td.code.new[contenteditable="true"]');
        const active = document.activeElement;
        cells.forEach((td) => {
          if (td === active) return;
          const idx = Number(td.dataset.rowIdx);
          if (Object.prototype.hasOwnProperty.call(this.edits, idx)) {
            td.innerText = this.edits[idx] == null ? '' : this.edits[idx];
          }
        });
      });
    },
    /* Re-fetch the diff for the current file without showing the loading
       overlay or resetting the editor. Called from the parent (vscode.vue)
       after a silent save so the editor stays mounted — no screen flash.
       Owns the parent's `diff`/`edits` swap, written in the same tick via
       $parent, so the saved text never blinks to a stale or "loading…" state. */
    async refreshDiffSilent() {
      try {
        const { data } = await axios.get('api/git/diff.json', {
          params: { path: this.selectedPath, staged: this.staged ? 1 : 0 },
        });
        this.$parent.diff = data;
        this.$parent.edits = {};
        this.$parent.blameRequest += 1;
      } catch (e) {
        this.$parent.showNotice(`refresh failed: ${String(e?.message || e)}`, 'err');
      }
    },
  },
});

const { rows, edits, selRange, leftPanePct, canEditRight, selectedPath, selectedDeleted, missingPaths, loading, binary, staged, inSel, isBlockStart, blockLen, displayKind, isReverted, intraSegments, syncScroll, startResize, reapplyEdits, hasRightCell, hasEdit, resizing, shownBlockGIdx, onBlockHover, onDiffLeave, onRightFocus, onRightBlur, onRightCursor, onRightInput, revertBlock, pickFile, stageBlock, foldToggle, clearSelection } = self.globals;
</script>

<style scoped>
.git-diff-editor { flex: 1; min-height: 0; display: flex; flex-direction: column; }
.empty { margin: auto; text-align: center; color: #858585; padding: 60px 20px; }
/* diff table (VSCode diff editor colors) */
.d2h-split { flex: 1; min-height: 0; display: flex; }
.d2h-pane { flex: 1; min-width: 0; overflow: auto; }
/* left diff pane keeps no vertical bar (one shared vertical scrollbar on the right) */
.d2h-pane.left::-webkit-scrollbar { width: 0; }
/* draggable splitter between the two comparison views (vscode sash: 4px) */
.d2h-splitter {
  flex: 0 0 4px;
  cursor: col-resize;
  position: relative;
  background: #1e1e1e;
  z-index: 5;
}
/* hover/drag line: sash.hoverBorder -> focusBorder #007FD4, rounded 2px */
.d2h-splitter::before {
  content: ''; position: absolute; left: 0; top: 1px;
  width: 100%; height: calc(100% - 2px);
  border-radius: 2px; background: transparent;
  transition: background-color .1s ease-out;
}
/* grip: three 2px dots (vscode modern sash), #CCCCCC at 40% */
.d2h-splitter::after {
  content: ''; position: absolute; left: 50%; top: 50%;
  width: 2px; height: 2px; border-radius: 50%;
  transform: translate(-50%, -50%);
  background: #cccccc66; color: #cccccc66;
  box-shadow: 0 -5px currentColor, 0 5px currentColor;
  transition: opacity .15s ease-out;
}
.d2h-splitter:hover::before, .d2h-splitter.resizing::before { background: #007FD4; }
.d2h-splitter:hover::after, .d2h-splitter.resizing::after { opacity: 0; }
/* block-action gutter: right edge of the left pane (after its code), pinned on
   horizontal scroll; the two buttons are centered on the line. */
.d2h-pane .act-cell { width: 40px; padding: 0; background: #1e1e1e; position: sticky; right: 0; z-index: 1; vertical-align: top; }
/* Reserve real width for the gutter: the buttons are absolutely positioned, so
   without in-flow content the column collapses to 0 and the buttons straddle the
   splitter. */
.d2h-pane .act-cell::before { content: ''; display: inline-block; width: 40px; height: 0; }
.d2h-pane .act-cell.has-actions { z-index: 3; }
.d2h col.col-act { background: none; width: 40px; }
.blk-actions {
  position: absolute; top: 50%; left: 50%; transform: translate(-50%, -50%);
  display: flex; flex-direction: column; z-index: 1;
}
.blk-btn {
  display: flex; align-items: center; justify-content: center;
  width: 20px; height: 20.8px; margin: 0; padding: 0;
  background: transparent; border: none; color: #c5c5c5; cursor: pointer;
  border-radius: 2px;
}
.blk-btn:hover { background: rgba(255, 255, 255, 0.12); color: #ffffff; }
table.d2h { border-collapse: collapse; width: 100%; font-family: "Menlo", "Consolas", monospace; font-size: 13px; color: #d4d4d4; }
table.d2h td { padding: 0 6px; white-space: pre; vertical-align: top; line-height: 1.6; text-align: left; }
/* editable right pane (Working Tree view): text caret, no focus ring */
table.d2h td.code.new[contenteditable="true"] { cursor: text; caret-color: #aeafad; }
table.d2h td.code.new[contenteditable="true"]:focus { outline: none; }
/* Cross-row selection (Shift+Arrow) in the editable pane: VSCode selection blue. */
table.d2h td.code.new.text-sel { background: #264f78; }
table.d2h td.ln {
  width: 48px;
  text-align: right;
  color: #858585;
  background: #1e1e1e;
  user-select: none;
  border-right: 1px solid #2d2d2d;
  /* Keep line numbers visible when long lines scroll horizontally, like
     VSCode's gutter. Row-state backgrounds below are opaque so code sliding
     underneath cannot show through. */
  position: sticky;
  left: 0;
  z-index: 2;
}
table.d2h td.code.old { }
/* The empty side of an added/deleted row must still occupy a line box; otherwise
   its <tr> collapses to 0 height in that pane and the two panes' rows drift apart
   vertically (fold hints end up on different lines). A zero-width space fixes it. */
table.d2h td.code.empty::after { content: "\200b"; }

/* VSCode-style diagonal deletion hatch: painted on the column so it stays
   continuous across rows; only transparent (empty) cells reveal it — i.e. the
   missing side of a deleted file (right) or a new file (left). */
table.d2h col {
  background: repeating-linear-gradient(
    135deg,
    transparent 0,
    transparent 4px,
    rgba(255, 255, 255, 0.07) 4px,
    rgba(255, 255, 255, 0.07) 5px
  );
}
/* Empty gutter cells (the missing side of an add/delete) keep the diagonal
   hatch, but need an opaque base: as sticky cells they slide over code that
   would otherwise show through a transparent background. */
table.d2h td.ln.empty {
  background-color: #1e1e1e;
  background-image: repeating-linear-gradient(
    135deg,
    transparent 0,
    transparent 4px,
    rgba(255, 255, 255, 0.07) 4px,
    rgba(255, 255, 255, 0.07) 5px
  );
}

tr.row-add td.code.new { background: rgba(155,185,85,0.12); box-shadow: inset 2px 0 0 #89b153; }
tr.row-add td.ln.new { background: #2d312a; }
tr.row-del td.code.old { background: rgba(239,68,68,0.12); box-shadow: inset 2px 0 0 #e0514f; }
tr.row-del td.ln.old { background: #372323; }
tr.row-mod td.code.old { background: rgba(239,68,68,0.12); box-shadow: inset 2px 0 0 #e0514f; }
tr.row-mod td.code.new { background: rgba(155,185,85,0.12); box-shadow: inset 2px 0 0 #89b153; }
tr.row-mod td.ln.old { background: #372323; }
tr.row-mod td.ln.new { background: #2d312a; }
/* A line removed in the current draft (right pane only): render it as a
   deletion so blank-line deletions are visible; it is omitted on save. */
tr.row-draft-del td.code.new.empty,
tr.row-draft-del td.ln.new.empty {
  background: rgba(239, 68, 68, 0.12);
  box-shadow: inset 2px 0 0 #e0514f;
}
tr.row-draft-del td.ln.new.empty { background: #372323; }
/* Intra-line (word) diff: brighter tint on the replaced words only. */
td.code .intra-del { background: rgba(239, 68, 68, 0.42); }
td.code .intra-add { background: rgba(78, 160, 82, 0.45); }
tr.row-context td.code { background: #1e1e1e; }
/* A reverted block is visually unchanged on both sides, including cells that
   were empty only because of the original add/delete row shape. */
tr.row-reverted td.ln.empty { background: #1e1e1e; }

/* collapsed unchanged regions (VSCode-style "N hidden lines" fold) */
tr.row-fold { cursor: pointer; }
tr.row-fold td.fold-cell {
  background: #252526;
  border-top: 1px solid #3c3c3c;
  border-bottom: 1px solid #3c3c3c;
  color: #858585;
  font-size: 12px;
  padding: 1px 6px;
  user-select: none;
  white-space: nowrap;
}
tr.row-fold:hover td.fold-cell { background: #2a2d2e; }
.fold-toggle {
  display: inline-flex;
  align-items: center;
  justify-content: center;
  background: transparent;
  border: none;
  border-radius: 2px;
  color: #a0a0a0;
  cursor: pointer;
  margin-right: 8px;
  padding: 0;
  vertical-align: middle;
}
.fold-toggle:hover { color: #3794ff; }
.fold-label { vertical-align: middle; }
</style>
