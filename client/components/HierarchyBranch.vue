<template>
    <span class="branch">
        <span class="branch-row" :class="{ expanded }" :ref="$refs.row">
            <a v-clipboard :data-clipboard-text="module" :data-lemma="module"
               :href="'?lemma=' + encodeURIComponent(module)">{{ module }}</a>
            <button v-if="expandable && !ancestors.includes(module) && children?.length !== 0"
                    type="button" :aria-expanded="expanded" :disabled="pending"
                    :aria-label="(expanded ? 'Collapse ' : 'Expand ') + module"
                    @pointerenter="scheduleExpand" @pointerleave="cancelExpand"
                    @pointerdown="cancelExpand" @pointercancel="cancelExpand"
                    @click.stop="toggle">{{ pending ? '…' : expanded ? '«««' : '»»»' }}</button>
            <small v-else-if="ancestors.includes(module)">Cycle</small>
        </span>
        <small v-if="failed">Could not load hierarchy. Click to retry.</small>
        <span v-if="expanded" class="hierarchy-list flyout" :ref="$refs.menu"
              @scroll="openPath.splice(ancestors.length)">
            <HierarchyBranch v-for="child in children" :key="child.module" :module="child.module" :expandable="child.expandable"
                             :direction="direction" :ancestors="[...ancestors, module]" :open-path="openPath" />
        </span>
    </span>
</template>

<script setup>
import Vue from "../js/vue.js";
import { clipboard as vClipboard } from "../js/clipboard.js";
import { previewBottom } from "../js/conclusionTooltip.js";
import { form_post } from "../js/http.js";

const props = defineProps(['module', 'expandable', 'direction', 'ancestors', 'openPath']);
const self = new Vue({
    props,
    data() {
        return { children: null, pending: false, failed: false, expandTimer: null };
    },
    $refs: { row: null, menu: null },
    computed: {
        expanded() {
            return !!this.children?.length && this.openPath[this.ancestors.length - 1] === this.module;
        },
    },
    watch: {
        expanded(open) {
            if (!open) return this.stopPositioning();
            window.addEventListener('resize', this.positionMenu);
            window.addEventListener('scroll', this.positionMenu);
            this.$nextTick(this.positionMenu);
        },
    },
    unmounted() {
        this.cancelExpand();
        this.stopPositioning();
    },
    methods: {
        stopPositioning() {
            window.removeEventListener('resize', this.positionMenu);
            window.removeEventListener('scroll', this.positionMenu);
        },
        positionMenu() {
            const menu = this.$refs.menu.value;
            if (!menu) return;
            const row = this.$refs.row.value;
            const list = row.closest('.hierarchy-list');
            const parent = list.getBoundingClientRect();
            const rect = row.getBoundingClientRect();
            const right = innerWidth - parent.right;
            const flip = right < menu.offsetWidth && parent.left > right;
            const x = flip ? parent.left - menu.offsetWidth : parent.right;
            const left = Math.max(0, Math.min(x, innerWidth - menu.offsetWidth));
            const height = menu.offsetHeight;
            const limit = Math.max(0, previewBottom() - height);
            const above = this.direction === 'callee';
            const preferred = Math.max(0, Math.min(above ? rect.bottom - height : rect.top, limit));

            // A flyout can turn back across earlier columns. Protect the rows
            // leading to this branch while allowing unused siblings to overlap.
            const occupied = [];
            for (let column = list; column; column = column.parentElement.closest('.hierarchy-list')) {
                const active = column.querySelector(':scope > .branch > .branch-row.expanded');
                if (!active) continue;
                const box = active.getBoundingClientRect();
                if (left < box.right && left + menu.offsetWidth > box.left) occupied.push(box);
            }
            const candidates = [preferred];
            for (const box of occupied) candidates.push(box.bottom + 4, box.top - height - 4);
            const fits = y => y >= 0 && y <= limit &&
                occupied.every(box => y >= box.bottom + 4 || y + height <= box.top - 4);
            const distance = y => Math.abs(y - preferred) + ((above ? y > preferred : y < preferred) ? limit : 0);
            const top = candidates.filter(fits).sort((a, b) => distance(a) - distance(b))[0] ?? preferred;
            menu.style.left = left + 'px';
            menu.style.top = top + 'px';
        },
        scheduleExpand(event) {
            if (event.pointerType !== 'mouse' || this.expanded || this.pending) return;
            this.cancelExpand();
            this.expandTimer = setTimeout(() => {
                if (!this.expanded) this.toggle();
            }, 400);
        },
        cancelExpand() {
            clearTimeout(this.expandTimer);
            this.expandTimer = null;
        },
        async toggle() {
            this.cancelExpand();
            if (this.pending) return;
            const level = this.ancestors.length - 1;
            const close = this.expanded;
            this.openPath.splice(level);
            if (close) return;
            this.openPath.push(this.module);
            if (this.children) return;
            this.pending = true;
            this.failed = false;
            try {
                const children = await form_post('request/hierarchy', { module: this.module, keyInput: this.direction, includeExpandable: 1 });
                if (!Array.isArray(children)) throw new Error('Invalid hierarchy');
                this.children = children;
            } catch {
                this.failed = true;
            } finally {
                this.pending = false;
            }
        },
    },
});
const { $refs, children, expanded, pending, failed, scheduleExpand, cancelExpand, toggle } = self.globals;
</script>

<style scoped>
.branch { display: block; }
.branch-row.expanded { background: #8882; }
.branch-row { display: flex; align-items: baseline; gap: 8px; }
.branch-row a { flex: 1; min-width: 0; font-size: inherit; }
.branch-row button {
    background: transparent;
    border: none;
    color: inherit;
    font: inherit;
    cursor: pointer;
    padding: 0 4px;
    border-radius: 3px;
}
.branch-row button:hover { background: #8883; }
</style>
