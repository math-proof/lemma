<template>
	<article v-if="self.doc" class="paper">
		<MarkdownDocument v-bind="self.doc.bind" />
	</article>
</template>

<script setup>
import { markRaw } from "vue"
import Vue from "../js/vue.js"
import MarkdownParser from "../parser/markdown.js"
import MarkdownDocument from "./MarkdownDocument.vue"

const props = defineProps({
	source: { type: String, default: "" },
});

function keepRaw(node) {
	if (node == null || typeof node !== "object")
		return node;
	markRaw(node);
	if (Array.isArray(node.args)) {
		markRaw(node.args);
		for (const child of node.args)
			keepRaw(child);
	}
	if (node.kwargs && typeof node.kwargs === "object")
		markRaw(node.kwargs);
	return node;
}

const self = new Vue({
	props,

	data: {
		doc: null,
	},

	created() {
		const md = new MarkdownParser();
		md.build(this.source || "");
		this.doc = keepRaw(md.root);
	},
});
</script>

<style>
.paper {
	padding: 28px 20px 80px;
	font-size: 16px;
	line-height: 1.65;
	background: #fff;
	color: #202124;
}
.paper h1 { font-size: 22px; font-weight: 500; margin: 0 0 16px; }
.paper h2 { font-size: 18px; font-weight: 500; margin: 1.4em 0 0.45em; }
.paper h3 { font-size: 16px; font-weight: 500; margin: 1.2em 0 0.4em; }
.paper a { color: #1a0dab; }
.paper code { font-family: ui-monospace, Consolas, monospace; font-size: 0.92em; }
.paper pre {
	overflow: auto;
	background: #f8f9fa;
	padding: 12px 14px;
	border-radius: 6px;
}
.paper hr { border: none; border-top: 1px solid #dadce0; margin: 18px 0; }
.paper table { border-collapse: collapse; margin: 0.8em 0; }
.paper th, .paper td {
	border: 1px solid #dadce0;
	padding: 6px 12px;
	vertical-align: top;
}
.paper th { background: #f8f9fa; font-weight: 500; }
.paper .katex-display { margin: 0.8em 0; }
.paper button.transparent { display: none; }
</style>
