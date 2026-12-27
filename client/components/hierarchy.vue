<template>
	<div v-conclusion>
		<hierarchyInformation :key-input=keyInput :deep=!deep></hierarchyInformation>
		<br>
		<hierarchyModule :ref="$refs.hierarchyModule" :module=module></hierarchyModule>
	</div>
</template>

<script setup>
import Vue from "../js/vue.js";
import { vConclusion } from "../js/conclusionTooltip.js";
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
		};
	},

	$refs: {
		hierarchyModule: null,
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

const { $refs, deep } = self.globals;
</script>

<style>
.hierarchy-tooltip {
	width: max-content;
	position: fixed;
	z-index: 1001;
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
