<template>
	<div class="page" :class="{ 'has-query': !!q || self.hasPreview }" @keydown=keydown>
		<header class="search-header">
			<div class="brand">
				<a href=".">{{ self.searchTitle }}</a>
			</div>
			<div class="search-slot">
				<searchForm variant="google" @preview-change="self.hasPreview = $event"
					@search-results="self.showResults" @search-pending="self.pending = $event"
					:ref="$refs.searchForm" :q=q :mode=mode :regularExpression=regularExpression :wholeWord=wholeWord :caseSensitive=caseSensitive :docstring=docstring :lean=lean :section="self.requestedSection" :replacement=replacement :limit=limit></searchForm>
			</div>
		</header>
		<main v-if="!self.pending" class="results">
			<template v-if="q">
				<TransitionGroup v-if="data.length" tag="ol" :name="self.animateRanking ? 'rank' : 'fixed'">
					<li v-for="(index, i) in self.resultOrder" :key="index">
						<searchLink :data="data[index]" :similarity="self.scores[index]" :searchMode=mode :ref="el => self.searchLink[i] = el"></searchLink>
					</li>
				</TransitionGroup>
				<p class="empty" v-else>No results for “{{q}}”.</p>
				<nav class="pager" v-if="more || offset > 0">
					<a v-if="offset > 0" class="prev" :href="prevHref">Previous</a>
					<a v-if="more" class="next" :href="nextHref" rel="next">Next</a>
				</nav>
			</template>
			<article v-else-if="self.homeDoc" class="home">
				<MarkdownDocument v-bind="self.homeDoc.bind" />
			</article>
		</main>
		<footer v-if="!q && !self.hasPreview && footer" class="beian" v-html="footer"></footer>
	</div>
</template>

<script setup>
import { markRaw } from "vue";
import Vue from "../js/vue.js";
import searchForm from "./searchForm.vue";
import searchLink from "./searchLink.vue";
import MarkdownDocument from "./MarkdownDocument.vue";
import MarkdownParser from "../parser/markdown.js";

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

console.log('import searchResult.vue');

const props = defineProps(['data', 'q', 'mode', 'caseSensitive', 'wholeWord', 'regularExpression', 'docstring', 'lean', 'section', 'replacement', 'limit', 'offset', 'more', 'exact', 'similar', 'home', 'footer']);

const self = new Vue({
	props,

	$refs: {
		searchForm: null,
	},

	data() {
		return {
			searchLink: [],
			hasPreview: false,
			pending: false,
			rankedOrder: null,
			scores: [],
			animateRanking: true,
			homeDoc: null,
		};
	},

	created() {
		this.parseHome();
	},

	watch: {
		q() {
			this._ranking?.abort();
		},
		home() {
			this.parseHome();
		},
	},

	computed: {
		searchTitle() {
			switch (document.documentElement.lang.split('-')[0]) {
				case 'zh': return '定理检索';
				case 'fr': return 'Recherche de lemmes';
				default: return 'Lemma Search';
			}
		},

		resultOrder() {
			return this.rankedOrder?.length === this.data.length
				? this.rankedOrder : this.data.map((_, i) => i);
		},
		requestedSection() {
			// Automatic searches report the matched section, which isn't a filter.
			return new URLSearchParams(location.search).has('section') ? this.section : null;
		},

		href() {
			return searchQuery(this, Number(this.offset) || 0);
		},

		nextHref() {
			var limit = Number(this.limit) || 100;
			return searchQuery(this, (Number(this.offset) || 0) + limit);
		},

		prevHref() {
			var limit = Number(this.limit) || 100;
			return searchQuery(this, Math.max(0, (Number(this.offset) || 0) - limit));
		},
	},

	methods: {
		async showResults(url, payload) {
			this._ranking?.abort();
			this.rankedOrder = null;
			this.scores = [];
			this.searchLink = [];
			history.pushState(null, '', url);
			window.addEventListener('popstate', this.restorePage);
			for (const key of Object.keys(this.$props)) {
				if (Object.hasOwn(payload, key))
					this.setAttribute(key, payload[key]);
			}
			await this.$nextTick();
			if (this.data.length > 1 || this.data[0]?.match === 'similar')
				this.rankResults();
		},

		restorePage() {
			location.reload();
		},

		async rankResults() {
			const page = location.href;
			const controller = this._ranking = new AbortController();
			try {
				// Give the initial list a paint before starting optional scoring.
				await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
				if (controller.signal.aborted || page !== location.href) return;
				const response = await fetch('./search/rank' + location.search, {signal: controller.signal});
				if (!response.ok) return;
				const {scores, hits} = await response.json();
				if (controller.signal.aborted || page !== location.href) return;
				const fields = ['module', 'section', 'lemmaId', 'latexId', 'match'];
				if (!Array.isArray(scores) || !Array.isArray(hits) ||
					scores.length !== this.data.length || hits.length !== this.data.length ||
					hits.some((hit, i) => fields.some(key => (hit[key] ?? null) !== (this.data[i][key] ?? null))))
					return;
				this.scores = scores;
				const group = i => this.data[i].match === 'similar' ? 1 : 0;
				const score = i => Number.isFinite(scores[i]) ? scores[i] : -1;
				const order = this.resultOrder.slice().sort((a, b) =>
					group(a) - group(b) || score(b) - score(a) || a - b);
				if (order.every((index, i) => index === i)) return;

				// At the top show the best hit. Further down keep the first visible row in place.
				const list = this.$el.querySelector('.results > ol');
				if (!list) return;
				const anchor = list.getBoundingClientRect().top < 0 &&
					Array.from(list.children).find(row => row.getBoundingClientRect().bottom > 0);
				const top = anchor && anchor.offsetTop;
				this.animateRanking = !anchor;
				this.rankedOrder = order;
				await this.$nextTick();
				if (anchor && anchor.isConnected)
					window.scrollBy(0, anchor.offsetTop - top);
			} catch (error) {
				if (!controller.signal.aborted)
					console.warn('Search ranking unavailable', error);
			}
		},

		parseHome() {
			if (!this.home) {
				this.homeDoc = null;
				return;
			}
			const md = new MarkdownParser();
			md.build(this.home);
			this.homeDoc = keepRaw(md.root);
		},

		keydown(event) {
			switch (event.key) {
			case 'h':
				if (!event.ctrlKey)
					break;
				console.log('ctrl+H for replacement');
				this.setAttribute('replacement', this.replacement == null? '' : null);
				event.preventDefault();
				break;
			case 'f':
				if (!event.ctrlKey)
					break;
				console.log('ctrl+F for search');
				this.searchForm.focus();
				event.preventDefault();
				break;
			}
		},

		async replace(event) {
			var {searchLink: [searchLink]} = this;
			await searchLink.replace();
			this.data.shift();
			this.$nextTick(() => {
				if (this.data.length)
					this.searchLink[0].focus();
			});
		},

		async replaceAll(event) {
			while (this.data.length)
				await this.replace();
		},

		window_open(module) {
			setTimeout(async seconds => {
				await sleep(seconds);
				window.open(
					location.origin + location.pathname + `?lemma=${module}#window.close`,
					'_blank'
				);
			}, 1000, 1);
		},
	},

	unmounted() {
		window.removeEventListener('popstate', this.restorePage);
		this._ranking?.abort();
	},

	async mounted() {
		document.title = this.searchTitle;
		var {hash} = location;
		if (hash !== '#window.close' && ['lean', 'latex'].includes(this.mode) &&
			(this.data?.length > 1 || this.data?.[0]?.match === 'similar'))
			this.rankResults();
		if (hash == '#window.close') {
			var count = 0;
			for (var {module} of this.data) {
				this.window_open(module);
				await sleep(1);
				console.log(`count = ${++count}
module = ${module}`);
			}
		}
	},
});

const { $refs, href, nextHref, prevHref, keydown } = self.globals;

function searchQuery(vm, offset, mode) {
	var {q, replacement, limit} = vm;
	var kwargs = {};
	if (q)
		kwargs.q = q.encodeURI();
	if (vm.caseSensitive)
		kwargs.caseSensitive = 'on';
	if (vm.wholeWord)
		kwargs.wholeWord = 'on';
	if (vm.regularExpression)
		kwargs.regularExpression = 'on';
	kwargs.mode = mode || vm.mode || 'lean';
	if (kwargs.mode == 'lean' && vm.section)
		kwargs.section = vm.section;
	if (kwargs.mode == 'latex' && vm.requestedSection)
		kwargs.section = vm.requestedSection;
	if (replacement)
		kwargs.replacement = replacement.encodeURI();
	if (limit)
		kwargs.limit = limit;
	if (offset > 0)
		kwargs.offset = offset;
	return '?' + get_url(kwargs);
}
</script>

<style scoped>
:global(html:has(.page)),
:global(body:has(.page)) {
	margin: 0;
	background-color: #fff;
}

.page {
	box-sizing: border-box;
	min-height: 100vh;
	padding: 0 20px 60px;
	background: #fff;
	font-family: Arial, sans-serif;
	color: #202124;
}

.search-header {
	display: flex;
	flex-direction: column;
	align-items: center;
	padding: 22px 0 10px;
	background: #fff;
}

.page:not(.has-query) {
	display: flex;
	flex-direction: column;
	/* No extra bottom gap: the beian footer docks to the very bottom of the page. */
	padding-bottom: 0;
}

.page:not(.has-query) .search-header {
	justify-content: center;
	padding-top: 8vh;
}

.page:not(.has-query) .results {
	flex: 1;
	width: 100%;
	max-width: none;
	margin: 12px 0 0;
}

.page:not(.has-query) .search-slot {
	flex: none;
	width: 100%;
}

/* Results page: logo left, search bar and results sharing the same column. */
.page.has-query {
	display: grid;
	grid-template-columns: max-content minmax(0, 1fr);
	column-gap: 20px;
	row-gap: 6px;
	align-items: start;
	align-content: start;
	padding-top: 22px;
}

.page.has-query .search-header {
	display: grid;
	grid-column: 1 / -1;
	grid-template-columns: subgrid;
	padding: 0;
	align-items: stretch;
}

.page.has-query .brand {
	grid-area: 2 / 1;
	align-self: center;
}

.page.has-query .search-slot,
.page.has-query .search-slot :deep(form.google) {
	display: grid;
	grid-template-columns: minmax(0, 1fr);
	grid-template-rows: subgrid;
	grid-column: 2;
	grid-row: 1 / 4;
	row-gap: 0;
}

.page.has-query .search-slot :deep(form.google) {
	grid-column: 1;
}

.page.has-query .search-slot :deep(.bar-row) {
	grid-row: 2;
}

.page.has-query .search-slot :deep(.ocr-preview) {
	grid-row: 1;
}

.page.has-query .search-slot :deep(.image-search) {
	grid-row: 3;
}

.page.has-query .results {
	grid-column: 2;
	width: 100%;
	min-width: 0;
	max-width: none;
	margin: 6px 0 0;
}

.brand {
	flex: none;
	font-size: 30px;
	font-weight: 500;
	letter-spacing: -1.5px;
	color: #5f6368;
	text-decoration: none;
	white-space: nowrap;
}

.page.has-query .brand {
	font-size: 26px;
	letter-spacing: -1.2px;
}

.brand .accent {
	color: #4285f4;
}

.brand a {
	color: inherit;
	text-decoration: none;
}

.page:not(.has-query) .brand {
	margin-bottom: 20px;
	font-size: 34px;
}

.search-slot {
	flex: 1;
	min-width: 0;
	max-width: 820px;
}

.results {
	max-width: 652px;
	margin: 8px 0 0;
}

ol {
	overflow-anchor: none;
	margin: 0;
	padding: 0;
	list-style: none;
	min-width: 0;
	max-width: 100%;
}

@media (prefers-reduced-motion: no-preference) {
	.rank-move {
		transition: transform 0.35s ease;
	}
}

li {
	margin: 0 0 28px;
	min-width: 0;
	max-width: 100%;
}

.empty {
	margin: 40px 0 12px;
	font-size: 14px;
	color: #5f6368;
	text-align: center;
}

.pager {
	display: flex;
	align-items: center;
	justify-content: center;
	gap: 32px;
	margin: 12px 0 28px;
	font-size: 18px;
}

.pager a {
	color: #1a0dab;
	text-decoration: none;
}

.pager a:hover {
	text-decoration: underline;
}

.pager .prev::before {
	content: "‹ ";
}

.pager .next::after {
	content: " ›";
}

.home {
	font-size: 14px;
	line-height: 1.55;
	color: #202124;
}

.home :deep(h1) {
	font-size: 20px;
	font-weight: 500;
	margin: 0 0 12px;
}

.home :deep(h2) {
	font-size: 16px;
	font-weight: 500;
	margin: 18px 0 8px;
}

.home :deep(a) {
	color: #1a0dab;
}

.home :deep(hr) {
	border: none;
	border-top: 1px solid #dadce0;
	margin: 18px 0;
}

.home :deep(button.transparent) {
	display: none;
}

.beian {
	margin-top: auto;
	padding: 28px 0 16px;
	text-align: center;
	font-size: 12px;
	color: #5f6368;
}

.beian :deep(img) {
	height: 18px;
	vertical-align: middle;
	margin-right: 6px;
}

.beian :deep(a) {
	color: #5f6368;
	text-decoration: none;
	margin: 0 8px;
}

.beian :deep(a:hover) {
	text-decoration: underline;
}
</style>
