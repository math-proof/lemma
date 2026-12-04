<template>
  <div class="welcome">
    <svg class="welcome-logo" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true">
      <path d="M23.15 2.587 18.21.21a1.494 1.494 0 0 0-1.705.29l-9.46 8.63-4.12-3.128a.999.999 0 0 0-1.276.057L.327 7.261A1 1 0 0 0 .326 8.74L3.899 12 .326 15.26a1 1 0 0 0 .001 1.479L1.65 17.94a.999.999 0 0 0 1.276.057l4.12-3.128 9.46 8.63a1.492 1.492 0 0 0 1.704.29l4.942-2.377A1.5 1.5 0 0 0 24 20.06V3.939a1.5 1.5 0 0 0-.85-1.352zm-5.146 14.861L10.826 12l7.178-5.448v10.896z"/>
    </svg>
    <div class="welcome-list" :class="{ hidden: welcomeListHidden }">
      <button class="welcome-item" @click="openView('explorer')">
        <span class="wi-icon">
          <span class="codicon codicon-files" aria-hidden="true"></span>
        </span>
        <span class="wi-label">Explorer</span>
        <span class="wi-keys"><kbd>Ctrl</kbd><i>+</i><kbd>Shift</kbd><i>+</i><kbd>E</kbd></span>
      </button>
      <button class="welcome-item" @click="openView('search')">
        <span class="wi-icon">
          <span class="codicon codicon-search" aria-hidden="true"></span>
        </span>
        <span class="wi-label">Search</span>
        <span class="wi-keys"><kbd>Ctrl</kbd><i>+</i><kbd>Shift</kbd><i>+</i><kbd>F</kbd></span>
      </button>
      <button class="welcome-item" @click="openView('scm')">
        <span class="wi-icon">
          <span class="codicon codicon-source-control" aria-hidden="true"></span>
        </span>
        <span class="wi-label">Source Control</span>
        <span class="wi-keys"><kbd>Ctrl</kbd><i>+</i><kbd>Shift</kbd><i>+</i><kbd>G</kbd></span>
      </button>
    </div>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";

const self = new Vue({
  data() {
    return {
      welcomeListHidden: false, // hide the hint list when it would be clipped
    };
  },

  mounted() {
    // Re-evaluate when the editor area resizes (panel open/close/maximize, window resize).
    this.setupWelcomeObserver();
    this.$nextTick(() => this.checkWelcomeFit());
    if (document.fonts && document.fonts.ready) {
      document.fonts.ready.then(() => this.checkWelcomeFit());
    }
  },

  unmounted() {
    if (this.welcomeRO) this.welcomeRO.disconnect();
  },

  methods: {
    /* Activity switching: call the parent's setActivity() directly. It lives
       in vscode.vue's methods block, so the runtime publishes it via
       defineExpose/$parent — no @activity prop threading needed. */
    openView(id) {
      this.$parent.setActivity(id);
    },
    /* If the welcome hint list is too tall to fit the editor area (e.g. the
       terminal panel is open or the window is short), hide it so it is never
       shown clipped through the middle — only the VSCode logo remains. */
    checkWelcomeFit() {
      const w = this.$el;
      if (!w) return;
      const list = w.querySelector('.welcome-list');
      if (!list) return;
      // Measure with the list visible; paint happens after this frame, so
      // there is no flicker before Vue re-applies the hidden class.
      list.classList.remove('hidden');
      this.welcomeListHidden = w.scrollHeight > w.clientHeight + 1;
    },
    /* Observe the .welcome element itself — when the panel opens/closes or
       resizes, .welcome shrinks/grows (its parent .main keeps the same size),
       so the observer must be on .welcome. */
    setupWelcomeObserver() {
      if (!('ResizeObserver' in window)) return;
      if (this.welcomeRO) this.welcomeRO.disconnect();
      const w = this.$el;
      if (!w) return;
      this.welcomeRO = new ResizeObserver(() => this.checkWelcomeFit());
      this.welcomeRO.observe(w);
    },
  },
});

const { welcomeListHidden, openView } = self.globals;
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
.codicon-source-control::before { content: "\ea68"; }
.codicon-search::before { content: "\ea6d"; }
.codicon-files::before { content: "\eaf0"; }

/* ---------- welcome / default page ---------- */
.welcome {
  height: 100%;
  display: flex;
  flex-direction: column;
  align-items: center;
  justify-content: center;
  gap: 34px;
  padding: 24px 0;
  /* If the hint list can't fully fit, checkWelcomeFit() hides it entirely so
     only the VSCode logo shows — never a list clipped through the middle.
     When the panel is maximized the whole editor group (welcome included) is
     hidden via .main.panel-maximized .editor-group in vscode.vue. */
  overflow: hidden;
}
.welcome-list.hidden { display: none; }
.welcome-logo {
  width: min(40vh, 380px);
  height: auto;
  flex-shrink: 0;
  color: #232323;
  pointer-events: none;
}
.welcome-list {
  display: flex;
  flex-direction: column;
  gap: 4px;
  width: 340px;
  flex-shrink: 0;
}
.welcome-item {
  display: flex;
  align-items: center;
  gap: 10px;
  width: 100%;
  padding: 5px 8px;
  background: none;
  border: none;
  border-radius: 4px;
  color: #cccccc;
  font: inherit;
  text-align: left;
  cursor: pointer;
}
.welcome-item:hover { background: #2a2d2e; }
.wi-icon { display: inline-flex; color: #9d9d9d; }
.wi-icon .codicon { font-size: 16px; }
.wi-label { flex: 1; }
.wi-keys { display: inline-flex; align-items: center; gap: 3px; color: #8a8a8a; }
.wi-keys kbd {
  min-width: 18px;
  padding: 1px 5px;
  background: #2d2d2d;
  border: 1px solid #3c3c3c;
  border-radius: 3px;
  font: inherit;
  font-size: 11px;
  line-height: 15px;
  text-align: center;
  color: #cccccc;
}
.wi-keys i { font-style: normal; color: #6b6b6b; }
</style>
