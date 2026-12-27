<template>
    <span class="hierarchy-link" @mouseenter="preview" @mouseleave="dismiss" @keydown.esc="dismiss">
        <a :href="module ? '?' + direction + '=' + encodeURIComponent(module) : fallback"
           :data-hierarchy="direction"><slot /></a>
        <span v-if="visible" v-conclusion class="hierarchy-list" :class="{ above }" :style="{ maxHeight }" @scroll="openPath.splice(0)">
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
            above: false,
            maxHeight: '',
            openPath: [],
            items: null,
            pending: false,
            failed: false,
        };
    },
    methods: {
        async preview(event) {
            if (!this.module) return;
            const rect = event.currentTarget.getBoundingClientRect();
            const below = previewBottom() - rect.bottom;
            const above = rect.top - 8;
            this.above = this.direction === 'callee' ? above >= 90 || above > below
                : below < 90 && above > below;
            this.maxHeight = Math.min(300, this.above ? above : below) + 'px';
            this.visible = true;
            if (this.items || this.pending) return;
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
            }
        },
        dismiss() {
            this.visible = false;
            this.openPath.splice(0);
        },
    },
});
const { visible, above, maxHeight, items, failed, preview, dismiss, openPath } = self.globals;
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
