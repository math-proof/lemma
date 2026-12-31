<template>
  <!-- Breadcrumb path bar, now self-contained: it owns its dropdown state,
       lazy folder loading, and outside-click close. Used inside both the diff
       editor and the plain code editor. Emits `pick-file` when a file row is
       picked so the parent can open it. -->
  <div class="diff-pathbar">
    <template v-for="(seg, idx) in pathParts" :key="idx">
      <span v-if="idx" class="pb-sep">›</span>
      <span class="pb-file-wrap" @keydown="onMenuKey($event, idx)">
        <button class="pb-file" :class="{ deleted: idx === pathParts.length - 1 && (selectedDeleted || missingPaths[selectedPath]), readonly: external }" :title="selectedPath" @click.stop="external ? null : togglePathMenu(idx)">{{ seg }}<span v-if="!external && idx === pathParts.length - 1" class="pb-caret">⌄</span></button>
        <div v-if="!external && pathMenuIdx === idx" class="path-menu" role="tree" @click.stop>
          <div v-for="row in menuRows" :key="row.kind + ':' + row.path"
               class="path-menu-item"
               role="treeitem" tabindex="-1" :aria-level="row.depth + 1"
               :aria-expanded="row.kind === 'dir' ? row.open : undefined"
               :class="{ 'path-menu-dir': row.kind === 'dir', active: row.path === self.focusPath }"
               :data-path="row.path"
               :style="{ paddingLeft: (8 + row.depth * 14) + 'px' }"
               @focus="self.focusPath = row.path"
               @click="row.kind === 'dir' ? toggleMenuFolder(row.path) : pickFile(row.path)">
            <span v-if="row.kind === 'dir'" class="pm-chevron" :class="{ open: row.open }">›</span>
            {{ row.name }}
          </div>
          <div v-if="!menuRows.length" class="path-menu-empty">No entries</div>
        </div>
      </span>
    </template>
    <span v-if="selectedDeleted || missingPaths[selectedPath]" class="pathbar-deleted"> (Deleted)</span>
  </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import axios from "axios";

const props = defineProps({
  selectedPath: { type: String, default: "" },
  selectedDeleted: Boolean,
  missingPaths: { type: Object, default: () => ({}) },
  // File outside the repo: show the absolute path, no folder dropdowns.
  external: Boolean,
});

const emit = defineEmits(["pick-file"]);

const self = new Vue({
  props,

  data() {
    return {
      pathMenuIdx: null,     // breadcrumb segment whose dropdown is open
      focusPath: "",
      menuRoot: "",          // root folder of the open breadcrumb dropdown
      menuData: {},          // lazily loaded children: dir path -> { dirs, files }
      menuTreeOpen: {},      // expanded folder paths inside the dropdown tree
    };
  },

  computed: {
    pathParts() {
      const p = this.selectedPath || "";
      if (!this.external) return p.split("/");
      // Absolute path: keep the leading "/" as its own crumb.
      const parts = p.split("/");
      if (parts[0] === "") parts[0] = "/";
      return parts;
    },
    /* The entry that continues the open file's path at the level of the
       dropdown currently open (its parent segment's child). */
    currentChild() {
      if (this.pathMenuIdx == null)
        return "";
      return this.pathParts.slice(0, this.pathMenuIdx + 1).join("/");
    },
    /* Flattened rows of the breadcrumb dropdown tree (folders expand inline). */
    menuRows() {
      const rows = [];
      const walk = (dir, depth) => {
        const d = this.menuData[dir];
        if (!d) return;
        for (const name of d.dirs || []) {
          const path = dir ? `${dir}/${name}` : name;
          const open = !!this.menuTreeOpen[path];
          rows.push({ kind: "dir", name, path, depth, open });
          if (open) walk(path, depth + 1);
        }
        for (const name of d.files || []) {
          rows.push({ kind: "file", name, path: dir ? `${dir}/${name}` : name, depth, open: false });
        }
      };
      walk(this.menuRoot, 0);
      return rows;
    },
  },

  watch: {
    /* Switching files (via tab/sidebar) closes any open breadcrumb menu, the
       same way the parent used to reset pathMenuIdx on file load. */
    selectedPath() {
      this.pathMenuIdx = null;
    },
  },

  mounted() {
    document.addEventListener("mousedown", this.onDocClick);
  },

  unmounted() {
    document.removeEventListener("mousedown", this.onDocClick);
  },

  methods: {
    /* Close the dropdown on any click outside it. */
    onDocClick(e) {
      if (this.pathMenuIdx != null && !e.target.closest(".diff-pathbar")) {
        this.pathMenuIdx = null;
      }
    },
    /* Each segment lists its sibling entries (folders + files) in the segment's
       parent folder — like VSCode's breadcrumb. */
    togglePathMenu(idx) {
      if (this.pathMenuIdx === idx) { this.pathMenuIdx = null; return; }
      this.pathMenuIdx = idx;
      this.focusPath = this.currentChild;
      this._prefix = "";
      this.menuRoot = this.pathParts.slice(0, idx).join("/");
      this.menuTreeOpen = {};
      this.menuData = {};
      this.loadMenuDir(this.menuRoot, true);
    },
    loadMenuDir(dir, reveal) {
      axios.get("api/dir-list.json", { params: { dir: dir || "" } })
        .then(({ data }) => {
          const children = (data && data.ok)
            ? { dirs: data.dirs || [], files: data.files || [] }
            : { dirs: [], files: [] };
          this.menuData = { ...this.menuData, [dir]: children };
          if (reveal) this.$nextTick(this.revealCurrent);
        })
        .catch(() => {
          this.menuData = { ...this.menuData, [dir]: { dirs: [], files: [] } };
        });
    },
    /* Scroll the dropdown straight to the current file (or the folder on its
       path), like VSCode's breadcrumb picker, instead of opening at the top. */
    revealCurrent() {
      const menu = this.$el && this.$el.querySelector(".path-menu");
      if (!menu) return;
      const target = menu.querySelector(".path-menu-item.active") || menu.querySelector(".path-menu-item");
      if (!target) return;
      target.focus({ preventScroll: true });
      const top = target.offsetTop - (menu.clientHeight - target.offsetHeight) / 2;
      menu.scrollTop = Math.max(0, top);
    },
    onMenuKey(event, idx) {
      if (this.pathMenuIdx !== idx || event.ctrlKey || event.altKey || event.metaKey || event.isComposing) return;
      const rows = this.menuRows;
      const index = rows.findIndex(row => row.path === this.focusPath);
      const row = rows[index];
      const key = event.key;
      let next = index;
      if (key === "Escape") {
        this.pathMenuIdx = null;
        event.currentTarget.querySelector("button").focus();
      } else if (key === "ArrowDown") next++;
      else if (key === "ArrowUp") next--;
      else if (key === "Home") next = 0;
      else if (key === "End") next = rows.length - 1;
      else if (key === "Enter" && row) {
        if (row.kind === "file") this.pickFile(row.path);
        else this.toggleMenuFolder(row.path);
      } else if (key === "ArrowRight" && row) {
        if (row.kind === "dir" && !row.open) this.toggleMenuFolder(row.path);
        else if (rows[index + 1]?.depth > row.depth) next++;
      } else if (key === "ArrowLeft" && row) {
        if (row.open) this.toggleMenuFolder(row.path);
        else if (row.depth) next = rows.findIndex(r => r.path === row.path.slice(0, row.path.lastIndexOf("/")));
      } else if (key.length === 1) {
        const prefix = event.timeStamp - this._typedAt < 800 ? this._prefix : "";
        this._typedAt = event.timeStamp;
        this._prefix = prefix + key.toLowerCase();
        const start = Math.max(0, index + (prefix ? 0 : 1));
        for (let i = 0; i < rows.length; i++) {
          const candidate = (start + i) % rows.length;
          if (rows[candidate].name.toLowerCase().startsWith(this._prefix)) {
            next = candidate;
            break;
          }
        }
      } else return;
      event.preventDefault();
      event.stopPropagation();
      if (key.length !== 1) this._prefix = "";
      if (next === index || !rows[next]) return;
      const target = event.currentTarget.querySelectorAll(".path-menu-item")[next];
      target.focus({ preventScroll: true });
      target.scrollIntoView({ block: "nearest" });
    },
    /* Expand/collapse a folder inside the dropdown (VSCode: tree, not list). */
    toggleMenuFolder(path) {
      const open = { ...this.menuTreeOpen };
      if (open[path]) delete open[path];
      else {
        open[path] = true;
        if (!this.menuData[path]) this.loadMenuDir(path);
      }
      this.menuTreeOpen = open;
    },
    pickFile(path) {
      this.pathMenuIdx = null;
      emit("pick-file", path);
    },
  },
});

const { pathParts, menuRows, pathMenuIdx, onMenuKey, togglePathMenu, toggleMenuFolder, pickFile } = self.globals;
</script>

<style scoped>
.pathbar-deleted { color: #f48771; }
.diff-pathbar {
  position: relative;
  display: flex;
  align-items: center;
  gap: 4px;
  padding: 4px 16px;
  background: #1e1e1e;
  border-bottom: 1px solid #252526;
  color: #858585;
  font-size: 11px;
  font-family: monospace;
  flex-shrink: 0;
}
.pb-sep { color: #6e6e6e; }
.pb-dir { color: #858585; }
.pb-file-wrap { position: relative; display: inline-flex; }
.pb-file {
  display: inline-flex; align-items: center; gap: 3px;
  margin: 0; padding: 1px 4px; background: transparent; border: none;
  color: #cccccc; font: inherit; cursor: pointer; border-radius: 2px;
}
.pb-file:hover { background: #2a2d2e; color: #ffffff; }
.pb-file.readonly { cursor: default; }
.pb-file.readonly:hover { background: transparent; color: #cccccc; }
.pb-file.deleted {
  color: #f48771;
  text-decoration: line-through;
  text-decoration-color: #f48771;
}
.pb-caret { font-size: 9px; color: #858585; }
.path-menu {
  position: absolute; top: 100%; left: 0; margin-top: 2px; z-index: 60;
  width: 260px; max-width: calc(100vw - 40px); max-height: 320px;
  overflow-y: auto; overflow-x: hidden;
  background: #252526; border: 1px solid #454545;
  box-shadow: 0 2px 8px rgba(0, 0, 0, 0.45); padding: 4px 0;
  font-family: monospace; font-size: 12px;
}
.path-menu-item {
  padding: 4px 12px; color: #cccccc; cursor: pointer; white-space: nowrap;
  overflow: hidden; text-overflow: ellipsis;
}
.pm-chevron {
  color: #858585; margin-right: 4px; font-size: 11px;
  display: inline-block; width: 10px; text-align: center;
  transition: transform 0.12s ease;
}
.pm-chevron.open { transform: rotate(90deg); }
.path-menu-item:hover { background: #04395e; color: #ffffff; }
.path-menu-item.active { background: #094771; color: #ffffff; }
.path-menu-empty { padding: 4px 12px; color: #858585; }
</style>
