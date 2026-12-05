<template>
  <div class="activity-bar">
    <div v-for="item in items" :key="item.id" class="ab-icon"
         :class="{ active: activity === item.id }" :title="item.title"
         @click="clickActivity(item.id)">
      <span class="codicon" :class="item.icon" aria-hidden="true"></span>
      <span v-if="item.badge && (totalChanges || (syncing && item.id === 'scm'))" class="ab-badge" :class="{ 'ab-badge-spin': syncing && item.id === 'scm' }">
        <template v-if="syncing && item.id === 'scm'"><span class="ab-spinner"></span></template>
        <template v-else>{{ totalChanges }}</template>
      </span>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
// Activity-bar entries: each view SFC exports its own icon/title, aggregated here.
import { activity as explorerActivity } from "./Explorer.vue";
import { activity as searchActivity } from "./Search.vue";
import { activity as scmActivity } from "./SourceControl.vue";

const props = defineProps({});
const self = new Vue({
  props,

  data() {
    return {
      // This component owns the active view id: 'explorer' | 'search' | 'scm' | ''.
      // vscode.vue reads it through $refs (see its currentActivity computed).
      activity: 'scm',
      _lastActivity: '', // last open view, restored when re-opening the sidebar
      items: [explorerActivity, searchActivity, scmActivity],
    };
  },

  computed: {
    /* Changed-file count for the SCM badge, computed in SourceControl.
       $parent.$refs.SourceControl is a ref (not auto-unwrapped in JS), hence
       .value; its value is the child's expose proxy, so .totalChanges is the
       unwrapped, reactive number. Null before the child mounts. */
    totalChanges() {
      return this.$parent?.$refs?.SourceControl?.value?.totalChanges ?? 0;
    },
    /* Sync in flight, owned by SourceControl (same refs path as the count). */
    syncing() {
      return this.$parent?.$refs?.SourceControl?.value?.syncing ?? false;
    },
  },

  methods: {
    setActivity(name) {
      this.activity = name;
    },
    /* Clicking the active icon toggles the side bar (like Ctrl+B); clicking
       another icon switches views. */
    clickActivity(id) {
      if (id === this.activity) this.toggleSidebar();
      else this.setActivity(id);
    },
    /* VSCode "View: Toggle Side Bar Visibility" (Ctrl+B). The sidebar is open
       whenever an activity-bar view (explorer/search/scm) is active; closing
       remembers the last view so reopening restores it. */
    toggleSidebar() {
      const views = ['explorer', 'search', 'scm'];
      if (views.indexOf(this.activity) !== -1) {
        this._lastActivity = this.activity;
        this.activity = '';
      } else {
        this.activity = this._lastActivity || 'explorer';
      }
    },
  },
});

const { items, activity, totalChanges, syncing, clickActivity } = self.globals;
</script>

<style scoped>
/* Activity-bar glyphs use the official VSCode codicon font (loaded from
   vscode.ejs, where the page <base> makes the font URL resolve correctly). */
.codicon {
  font: normal normal normal 24px/1 codicon;
  display: inline-block;
  text-align: center;
  text-transform: none;
  text-rendering: auto;
  font-synthesis: none;
  -webkit-font-smoothing: antialiased;
}
.codicon-source-control::before { content: "\ea68"; }
.codicon-search::before { content: "\ea6d"; }
.codicon-files::before { content: "\eaf0"; }

/* ---------- activity bar ---------- */
.activity-bar {
  width: 40px;
  flex-shrink: 0;
  background: var(--bg-activity);
  display: flex;
  flex-direction: column;
  align-items: center;
  padding-top: 8px;
}
.ab-icon {
  width: 40px;
  height: 40px;
  display: flex;
  align-items: center;
  justify-content: center;
  font-size: 22px;
  color: #858585;
  cursor: pointer;
  position: relative;
}
.ab-icon:hover { color: #ffffff; }
.ab-icon.active { color: #ffffff; }
.ab-icon.active::before {
  content: '';
  position: absolute;
  left: 0; top: 0; bottom: 0;
  width: 2px;
  background: #ffffff;
}
.ab-icon .ab-badge {
  position: absolute;
  right: 6px;
  bottom: 6px;
  min-width: 16px;
  height: 16px;
  padding: 0 3px;
  box-sizing: border-box;
  background: #007acc;
  color: #ffffff;
  border-radius: 8px;
  font-size: 10px;
  font-weight: 700;
  line-height: 16px;
  text-align: center;
  pointer-events: none;
}
/* While syncing, the SCM count badge turns into a small spinning circle (VSCode). */
.ab-icon .ab-badge.ab-badge-spin {
  border-radius: 50%;
  width: 16px;
  min-width: 16px;
  padding: 0;
  display: inline-flex;
  align-items: center;
  justify-content: center;
}
.ab-icon .ab-badge .ab-spinner {
  width: 10px;
  height: 10px;
  box-sizing: border-box;
  border-radius: 50%;
  border: 2px solid rgba(255, 255, 255, 0.35);
  border-top-color: #ffffff;
  animation: ab-badge-spin 0.8s linear infinite;
}
@keyframes ab-badge-spin { to { transform: rotate(360deg); } }
</style>
