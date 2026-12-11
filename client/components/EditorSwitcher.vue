<template>
  <!-- Alt+Arrow editor switcher: held open while Alt is down; releasing Alt
       activates the highlighted entry. -->
  <div class="editor-switch-backdrop" @click="close()">
    <div class="editor-switch" @click.stop>
      <div class="es-list">
        <div v-for="(tab, i) in tabs" :key="tab.kind + ':' + (tab.kind === 'search' ? tab.id : tab.path)"
             class="es-item" :class="{ active: i === index }"
             @mousemove="hover(i)"
             @click="choose(i)">
          <span class="codicon" :class="tab.kind === 'search' ? 'codicon-search' : 'codicon-file'" aria-hidden="true"></span>
          <span class="es-name">{{ label(tab) }}</span>
          <span v-if="directory(tab)" class="es-dir">{{ directory(tab) }}</span>
          <span v-if="tab.kind === 'preview'" class="es-preview">{{ tab.staged ? '(Index)' : '(Working Tree)' }}</span>
        </div>
      </div>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import { tabLabel } from "../js/editorTabs.js";

/* Stable fallback so prop-less computed reads don't churn. */
const EMPTY = [];

const self = new Vue({
  computed: {
    /* Tab strip and highlighted entry are owned by vscode.vue. */
    tabs() {
      return this.$parent?.editorTabs ?? EMPTY;
    },
    index() {
      return this.$parent?.editorSwitch?.index ?? 0;
    },
  },

  watch: {
    index() { this.queueReveal(); },
    tabs() { this.queueReveal(); },
  },

  mounted() {
    this.queueReveal();
  },

  methods: {
    label(tab) { return tabLabel(tab); },
    directory(tab) {
      if (!tab || tab.kind === 'search' || !tab.path) return '';
      const p = String(tab.path);
      const i = p.lastIndexOf('/');
      return i >= 0 ? p.slice(0, i) : '';
    },
    queueReveal() {
      this.$nextTick(() => {
        const list = this.$el?.querySelector('.es-list');
        const active = this.$el?.querySelector('.es-item.active');
        if (!list || !active) return;
        const lr = list.getBoundingClientRect();
        const ar = active.getBoundingClientRect();
        if (ar.top < lr.top) list.scrollTop -= lr.top - ar.top;
        else if (ar.bottom > lr.bottom) list.scrollTop += ar.bottom - lr.bottom;
      });
    },
    choose(i) { this.$parent?.selectEditorSwitch?.(i); },
    hover(i) {
      const p = this.$parent;
      if (p && p.editorSwitch) p.editorSwitch.index = i;
    },
    close() { this.$parent?.cancelEditorSwitch?.(); },
  },
});

const { tabs, index, label, directory, choose, hover, close } = self.globals;
</script>

<style scoped>
.codicon {
  font: normal normal normal 18px/1 codicon;
  display: inline-block;
  text-align: center;
  text-transform: none;
  text-rendering: auto;
  -webkit-font-smoothing: antialiased;
  flex: none;
}
.codicon-file::before { content: "\ea7b"; }
.codicon-search::before { content: "\ea6d"; }

.editor-switch-backdrop {
  position: fixed;
  inset: 0;
  z-index: 3000;
  background: rgba(0, 0, 0, 0.12);
}
.editor-switch {
  position: absolute;
  top: 4px;
  left: 50%;
  transform: translateX(-50%);
  width: 600px;
  max-width: calc(100vw - 40px);
  background: #252526;
  border: 1px solid #454545;
  border-radius: 5px;
  box-shadow: 0 6px 24px rgba(0, 0, 0, 0.5);
  overflow: hidden;
}
.es-list {
  max-height: 440px;
  overflow-y: auto;
  padding: 4px 0;
}
.es-item {
  display: flex;
  align-items: center;
  gap: 7px;
  height: 24px;
  padding: 0 10px;
  cursor: pointer;
  color: #cccccc;
  font: 13px/24px -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
  white-space: nowrap;
  overflow: hidden;
}
.es-item.active { background: #04395e; color: #ffffff; }
.es-item .codicon { color: #c5c5c5; font-size: 16px; }
.es-item.active .codicon { color: #ffffff; }
.es-name { flex: none; }
.es-dir {
  min-width: 0;
  overflow: hidden;
  text-overflow: ellipsis;
  color: #8b8b8b;
  font-size: 12px;
}
.es-item.active .es-dir { color: #c8d9ea; }
.es-preview { flex: none; color: #8b8b8b; font-size: 11px; }
.es-item.active .es-preview { color: #c8d9ea; }
</style>
