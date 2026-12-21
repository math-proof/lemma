<template>
	<div @pointerover="preview" @pointerout="dismiss">
		<hierarchyInformation :key-input=keyInput :deep=!deep></hierarchyInformation>
		<br>
		<hierarchyModule :ref="$refs.hierarchyModule" :module=module></hierarchyModule>
		<div v-if="conclusion" :ref="$refs.tooltip" role="tooltip" class="hierarchy-tooltip"></div>
	</div>
</template>

<script setup>
import Vue from "../js/vue.js";
import { katex } from "../js/katex.js";
import { form_post } from "../js/http.js";
import hierarchyInformation from "./hierarchyInformation.vue";
import hierarchyModule from "./hierarchyModule.vue";

console.log('import hierarchy.vue');

const props = defineProps(['module', 'graph', 'traceback', 'keyInput', 'deep']);

const self = new Vue({
	props,

	data() {
		return {
			// Shared across all hierarchyModule nodes (via $parent walk); first mention can
			// auto-expand; later mentions start collapsed but »»» still expands in place;
			// leaf dups stay plain link.
			_hierarchySeen: new Set(),
			conclusion: '',
			previewId: 0,
		};
	},

	$refs: {
		hierarchyModule: null,
		tooltip: null,
	},

	computed: {
		deep() {
			// Prefer the createApp prop (`?deep=`).
			var p = this.$props && this.$props.deep;
			if (p === true || p === 1 || p === '1' || p === 'true')
				return true;
			// Query string (same shape links emit: &deep=1).
			var q = new URLSearchParams(location.search).get('deep');
			if (q === '1' || q === 'true')
				return true;
			// Transitional fallback for old #deep bookmarks.
			var hash = location.hash;
			if (hash){
				hash = hash.slice(1);
				if (hash == 'deep')
					return true;
			}
			return false;
		},
	},

	methods: {
		dismiss() {
			this.previewId++;
			this.conclusion = '';
		},

		async preview(event) {
			const link = event.target.closest('a.result-title');
			if (!link || event.pointerType === 'touch') return;
			const request = ++this.previewId;
			try {
				const { latex } = await form_post('request/conclusion', { module: link.dataset.clipboardText });
				if (this.previewId !== request || !latex) return;
				this.conclusion = latex;
				await this.$nextTick();
				if (this.previewId !== request) return;
				const el = this.$refs.tooltip.value;
				katex.render(latex, el, { displayMode: true, throwOnError: false, strict: false });
				const rect = link.getBoundingClientRect();
				el.style.left = Math.max(8, Math.min(rect.left, innerWidth - el.offsetWidth - 8)) + 'px';
				el.style.top = (rect.bottom + el.offsetHeight + 16 <= innerHeight
					? rect.bottom + 6 : Math.max(8, rect.top - el.offsetHeight - 6)) + 'px';
			} catch (error) {
				if (this.previewId === request) this.dismiss();
				console.warn('Cannot preview lemma', error);
			}
		},
	},

	unmounted() {
		this.dismiss();
	},

	mounted() {
		var hierarchyModule = this.hierarchyModule;
		if (this.deep){
			hierarchyModule.deep = true;
		}
		else{
			hierarchyModule.show = true;
		}
	},
});

const { $refs, deep, conclusion, preview, dismiss } = self.globals;
</script>

<style>
.hierarchy-tooltip {
	position: fixed;
	z-index: 1000;
	pointer-events: none;
	background: Canvas;
	color: CanvasText;
	border: 1px solid #8886;
	border-radius: 6px;
	padding: 8px 12px;
	box-shadow: 0 3px 12px #0002;
}
.hierarchy-tooltip .katex-display { margin: 0; }
</style>
