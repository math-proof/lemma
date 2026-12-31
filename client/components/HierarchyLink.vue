<template>
    <span class="hierarchy-link" @mouseenter="preview" @mouseleave="dismiss" @keydown.esc="dismiss">
        <a :href="module ? '?' + direction + '=' + encodeURIComponent(module) : fallback"
           :data-hierarchy="direction"><slot /></a>
        <span v-if="visible" v-conclusion class="hierarchy-list" :class="{ above: direction === 'callee' }" @scroll="openPath.splice(0)">
            <strong>{{ direction === 'callee' ? 'Callers' : 'Callees' }}</strong>
            <span v-if="failed">Could not load hierarchy</span>
            <span v-else-if="!items">Loading…</span>
            <span v-else-if="!items.length">None</span>
            <HierarchyBranch v-for="item in items" :key="item.module" :module="item.module" :expandable="item.expandable"
                             :direction="direction" :ancestors="[module]" :open-path="openPath" />
        </span>
    </span>
</template>

<script setup>
import Vue from "../js/vue.js";
import HierarchyBranch from "./HierarchyBranch.vue";
import { vConclusion, previewBottom } from "../js/conclusionTooltip.js";
import { form_post } from "../js/http.js";

const props = defineProps(['module', 'direction', 'fallback']);
const self = new Vue({
    props,
    data() {
        return {
            visible: false,
            openPath: [],
            items: null,
            pending: false,
            failed: false,
        };
    },
    methods: {
        async preview() {
            if (!this.module) return;
            this.visible = true;
            if (this.items || this.pending) return this.revealMenu();
            this.pending = true;
            this.failed = false;
            try {
                const items = await form_post('request/hierarchy', { module: this.module, keyInput: this.direction, includeExpandable: 1 });
                if (Array.isArray(items)) this.items = items;
                else this.failed = true;
            } catch {
                this.failed = true;
            } finally {
                this.pending = false;
                this.revealMenu();
            }
        },
        async revealMenu() {
            await this.$nextTick();
            if (!this.visible) return;
            const menu = this.$el.querySelector('.hierarchy-list');
            if (!menu) return;
            const rect = menu.getBoundingClientRect();
            const delta = this.direction === 'callee'
                ? Math.min(0, rect.top - 8)
                : Math.max(0, rect.bottom - previewBottom());
            if (delta) window.scrollBy({ top: delta, behavior: 'instant' });
        },
        dismiss() {
            this.visible = false;
            this.openPath.splice(0);
        },
    },
});
const { visible, items, failed, preview, dismiss, openPath } = self.globals;
</script>

<style>
.hierarchy-link { position: relative; display: inline-block; }
.hierarchy-link > a { font-size: inherit; }
.hierarchy-list {
    position: absolute;
    z-index: 1000;
    top: 100%;
    left: 0;
    width: max-content;
    max-width: min(44rem, 85vw);
    max-height: min(300px, 60vh);
    box-sizing: border-box;
    overflow: auto;
    padding: 8px 12px;
    background: Canvas;
    color: CanvasText;
    border: 1px solid #8886;
    border-radius: 6px;
    box-shadow: 0 3px 12px #0002;
    font: 14px/1.6 system-ui, sans-serif;
    text-align: left;
    white-space: normal;
    overflow-wrap: anywhere;
}
.hierarchy-link > .hierarchy-list.above { top: auto; bottom: 100%; }
.hierarchy-list.flyout { position: fixed; }
.hierarchy-list > * { display: block; font-size: inherit; }
</style>
