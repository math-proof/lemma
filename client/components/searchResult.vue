<template>
	<div class="page" :class="{ 'has-query': !!q }" @keydown=keydown>
		<header class="search-header">
			<div class="brand" :class="{ small: !!q }">
				<select class="mode" name="mode" form="search" aria-label="search mode" :value="mode" @change="onMode">
					<option value="lean">lean</option>
					<option value="path">path</option>
					<option value="nlp">nlp</option>
					<option value="agent">agent</option>
				</select><a href="."> search</a>
			</div>
			<div class="search-slot">
				<searchForm variant="google" :ref="$refs.searchForm" :q=q :mode=mode :regularExpression=regularExpression :wholeWord=wholeWord :caseSensitive=caseSensitive :docstring=docstring :lean=lean :section=section :replacement=replacement :limit=limit></searchForm>
			</div>
		</header>
		<main class="results">
			<template v-if="q && mode == 'agent'">
		<section class="agent">
			<button v-if="agentSettled" type="button" class="dsh-completed" :data-open="agentTraceOpen ? '' : undefined" :disabled="!agentItems.length" :aria-expanded="agentItems.length ? (agentTraceOpen ? 'true' : 'false') : undefined" @click="toggleAgentTrace">
				<span>{{agentState == 'error' ? 'Failed' : 'Completed in '}}</span><span v-if="agentState != 'error'" class="dsh-duration">{{agentElapsed}}</span>
				<svg v-if="agentItems.length" class="dsh-completed-chevron" viewBox="1 1 14 14" fill="none" stroke-width="1" aria-hidden="true"><path vector-effect="non-scaling-stroke" d="M4 6L7.29289 9.29289C7.68342 9.68342 8.31658 9.68342 8.70711 9.29289L12 6" stroke="currentColor"></path></svg>
			</button>
			<ol v-if="agentItems.length && (agentRunning || agentTraceOpen)" class="agent-trace">
				<li v-for="item, i of agentItems" :key="i" class="dsh-fold" :data-expanded="item.open ? '' : undefined" :data-error="item.state == 'error' ? '' : undefined">
					<div class="dsh-row" role="button" tabindex="0" :aria-expanded="item.open ? 'true' : 'false'" @click="toggleAgent(i)" @keydown.enter.prevent="toggleAgent(i)" @keydown.space.prevent="toggleAgent(i)">
						<span class="dsh-leading">
							<svg v-if="item.open" class="dsh-glyph" viewBox="1 1 14 14" fill="none" stroke-width="1" aria-hidden="true"><path vector-effect="non-scaling-stroke" d="M12 10L8.70711 6.70711C8.31658 6.31658 7.68342 6.31658 7.29289 6.70711L4 10" stroke="currentColor"></path></svg>
							<template v-else>
								<svg v-if="item.kind == 'think'" class="dsh-glyph dsh-icon" viewBox=".75 .75 14.5 14.5" fill="none" stroke-width="1" aria-hidden="true"><path vector-effect="non-scaling-stroke" d="M10.2854 5.71481C12.9673 8.39663 14.1182 11.5938 12.8562 12.8559C11.5942 14.1179 8.39706 12.9669 5.71518 10.2851C3.03333 7.60323 1.88236 4.40608 3.14441 3.14403C4.40644 1.882 7.6036 3.03297 10.2854 5.71481Z" stroke="currentColor"></path><path vector-effect="non-scaling-stroke" d="M10.2854 10.2851C7.6036 12.9669 4.40644 14.1179 3.14441 12.8559C1.88236 11.5938 3.03333 8.39663 5.71518 5.71481C8.39706 3.03297 11.5942 1.882 12.8562 3.14403C14.1182 4.40608 12.9673 7.60323 10.2854 10.2851Z" stroke="currentColor"></path><path d="M8.86291 8.0002C8.86291 8.47549 8.47762 8.86087 8.00224 8.86087C7.52694 8.86087 7.1416 8.47549 7.1416 8.0002C7.1416 7.52485 7.52694 7.13953 8.00224 7.13953C8.47762 7.13953 8.86291 7.52485 8.86291 8.0002Z" fill="currentColor"></path></svg>
								<svg v-else class="dsh-glyph dsh-icon" viewBox="0 0 16 16" fill="none" stroke-width="1" aria-hidden="true"><path vector-effect="non-scaling-stroke" d="M2 3L7 8L2 13" stroke="currentColor"></path><path vector-effect="non-scaling-stroke" d="M9 13H14" stroke="currentColor"></path></svg>
								<svg class="dsh-glyph dsh-chevron" viewBox="1 1 14 14" fill="none" stroke-width="1" aria-hidden="true"><path vector-effect="non-scaling-stroke" d="M4 6L7.29289 9.29289C7.68342 9.68342 8.31658 9.68342 8.70711 9.29289L12 6" stroke="currentColor"></path></svg>
							</template>
						</span>
						<span class="dsh-title">{{item.label}}</span>
						<span v-if="!item.open && agentPreview(item.summary || item.text)" class="dsh-sep" aria-hidden="true"></span>
						<span v-if="!item.open" class="dsh-summary">{{agentPreview(item.summary || item.text)}}</span>
					</div>
					<pre v-if="item.open" class="dsh-body" :class="{ 'is-think': item.kind == 'think' }">{{item.text}}</pre>
				</li>
			</ol>
			<div v-if="agentRunning" class="dsh-running">
				<span class="dsh-running-icon" aria-hidden="true"><svg viewBox="0 0 16 16" fill="none" width="100%" height="100%"><path d="M8.844 13.742C8.967 12.328 8.45 10.4 8.45 9.65C8.45 8.94 8.88 8.43 9.6 8.43C11.285 8.43 12.106 8.281 12.685 8.104C13.71 7.791 14.585 6.768 15.055 5.945C15.137 5.803 14.99 5.641 14.829 5.671C13.829 5.86 12.828 5.376 11.827 4.978C10.659 4.514 9.491 4.707 8.935 4.876C8.805 4.915 8.658 4.819 8.636 4.686C8.468 3.643 7.405 2.615 5.498 2.238C4.54 2.048 3.748 1.574 3.347 1.202C3.252 1.113 3.088 1.125 3.03 1.242C2.628 2.059 2.168 3.82 5.248 6.115C5.82 6.494 6.31 6.785 6.574 7.637C6.72 8.104 6.157 9.168 6.061 9.368C5.157 11.27 5.089 12.19 4.926 13.742" stroke="currentColor" stroke-width="1"></path></svg></span>
				<span class="dsh-running-text">Deep diving for {{agentElapsed}} ···</span>
			</div>
			<p v-if="agentError" class="agent-error">{{agentError}}</p>
			<hr v-if="agentAnswer && agentItems.length" class="agent-rule">
			<div v-if="agentAnswer" class="agent-answer" v-html="agentHtml"></div>
				</section>
			</template>
			<template v-else-if="q">
				<ol v-if="data.length">
					<li v-for="data, i of data">
						<searchLink :data=data :ref="el => self.searchLink[i] = el"></searchLink>
					</li>
				</ol>
				<p class="empty" v-else>No results for “{{q}}”.</p>
				<nav class="pager" v-if="more || offset > 0">
					<a v-if="offset > 0" class="prev" :href="prevHref">Previous</a>
					<a v-if="more" class="next" :href="nextHref" rel="next">Next</a>
				</nav>
			</template>
			<article v-else-if="home" class="home" v-html="home"></article>
		</main>
		<footer v-if="!q && footer" class="beian" v-html="footer"></footer>
	</div>
</template>

<script setup>
import Vue from "../js/vue.js";
import searchForm from "./searchForm.vue";
import searchLink from "./searchLink.vue";
import MarkdownParser from "../parser/markdown.js";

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
			agentState: '',
			agentAnswer: '',
			agentError: '',
			agentItems: [],
			agentStarted: 0,
			agentNow: 0,
			agentTraceOpen: false,
		};
	},

	computed: {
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

		agentHtml() {
			return agentMarkdownHtml(this.agentAnswer);
		},
		agentRunning() {
			return this.agentState == 'running';
		},
		agentSettled() {
			return this.agentState == 'done' || this.agentState == 'error';
		},
		agentElapsed() {
			var total = Math.max(1, Math.floor(((this.agentNow || this.agentStarted) - this.agentStarted) / 1000));
			var hours = Math.floor(total / 3600);
			var minutes = Math.floor(total / 60) % 60;
			var text = '';
			if (hours)
				text += hours + 'h ';
			if (total >= 60)
				text += minutes + 'm ';
			return text + (total % 60) + 's';
		},
	},

	methods: {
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

		onMode(event) {
			var mode = event.target.value;
			this.setAttribute('mode', mode);
			if (this.q)
				location.search = searchQuery(this, 0, mode);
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

		toolLabel(name) {
			var key = String(name || '').toLowerCase();
			if (/bash|shell|pwsh|powershell|exec|command/.test(key))
				return 'Pwsh';
			if (key == 'grep' || key == 'rg')
				return 'Grep';
			if (key == 'read' || key == 'read_file')
				return 'Read';
			return name || 'Tool';
		},

		agentPreview(text) {
			var line = String(text || '').split(/\r?\n/).find(function (part) { return part.trim(); }) || '';
			return line.replace(/\*\*/g, '').trim();
		},

		toggleAgent(i) {
			var item = this.agentItems[i];
			if (item)
				this.agentItems.splice(i, 1, { ...item, open: !item.open });
		},

		toggleAgentTrace() {
			if (this.agentItems.length)
				this.agentTraceOpen = !this.agentTraceOpen;
		},

		startAgentClock() {
			this.stopAgentClock();
			this.agentStarted = Date.now();
			this.agentNow = this.agentStarted;
			var vm = this;
			this._agentClock = setInterval(function () {
				vm.agentNow = Date.now();
			}, 1000);
		},

		stopAgentClock() {
			if (this._agentClock) {
				clearInterval(this._agentClock);
				this._agentClock = 0;
				if (this.agentStarted)
					this.agentNow = Date.now();
			}
		},

		applyAgentEvent(event) {
			if (!event || typeof event != 'object')
				return;
			if (event.type == 'tool_call') {
				var input = event.input || {};
				var command = input.command || input.pattern || input.query || input.path || event.command || event.pattern || event.query || event.path || '';
				var summary = input.description || event.description || command;
				var tool = event.tool || 'tool';
				this._agentTool = tool;
				this.agentItems.push({
					kind: 'tool',
					tool,
					label: this.toolLabel(tool),
					summary: String(summary),
					text: String(command),
					open: false,
					state: 'running',
				});
			} else if (event.type == 'tool_result') {
				var name = event.tool || this._agentTool || '';
				var items = this.agentItems;
				for (var i = items.length - 1; i >= 0; i--) {
					if (items[i].kind == 'tool' && items[i].tool == name && items[i].state == 'running') {
						var extra = event.text || event.output || '';
						var text = items[i].text;
						if (extra)
							text = (text ? text + '\n' : '') + String(extra);
						items.splice(i, 1, {
							...items[i],
							text,
							state: event.status == 'error' || event.ok === false ? 'error' : 'done',
						});
						break;
					}
				}
			} else if (event.type == 'thinking' && event.text) {
				var last = this.agentItems[this.agentItems.length - 1];
				if (last && last.kind == 'think')
					this.agentItems.splice(this.agentItems.length - 1, 1, { ...last, text: last.text + event.text });
				else
					this.agentItems.push({ kind: 'think', label: 'Think', text: event.text, open: false });
			} else if (event.type == 'text' && event.text) {
				this.agentAnswer += (this.agentAnswer ? '\n' : '') + event.text;
			} else if (event.type == 'final') {
				if (event.text)
					this.agentAnswer = event.text;
				this.agentState = 'done';
			} else if (event.type == 'error') {
				this.agentError = event.message || 'agent search failed';
				this.agentState = 'error';
			}
		},

		async agentSearch() {
			if (this.mode != 'agent' || !this.q)
				return;
			this.agentState = 'running';
			this.agentError = '';
			this.agentAnswer = '';
			this.agentItems = [];
			this.agentTraceOpen = false;
			this.startAgentClock();
			var abort = new AbortController();
			this._agentAbort = abort;
			try {
				var res = await fetch('request/agent-search?q=' + encodeURIComponent(this.q), { signal: abort.signal });
				if (!res.ok || !res.body) {
					var failed = await res.json().catch(() => ({}));
					this.agentError = failed.error || 'agent search failed';
					this.agentState = 'error';
					return;
				}
				var reader = res.body.getReader();
				var decoder = new TextDecoder();
				var buf = '';
				while (true) {
					var chunk = await reader.read();
					if (chunk.done)
						break;
					buf += decoder.decode(chunk.value, { stream: true });
					var nl;
					while ((nl = buf.indexOf('\n')) >= 0) {
						var line = buf.slice(0, nl).trim();
						buf = buf.slice(nl + 1);
						if (!line)
							continue;
						try {
							this.applyAgentEvent(JSON.parse(line));
						} catch {
						}
					}
				}
				if (this.agentState == 'running')
					this.agentState = 'done';
			} catch (e) {
				if (e && e.name != 'AbortError') {
					this.agentError = e && e.message ? e.message : 'agent search failed';
					this.agentState = 'error';
				}
			} finally {
				if (this.agentState == 'running')
					this.agentState = 'done';
				this.agentTraceOpen = false;
				for (var n = 0; n < this.agentItems.length; n++) {
					if (this.agentItems[n].open)
						this.agentItems.splice(n, 1, { ...this.agentItems[n], open: false });
				}
				this.stopAgentClock();
			}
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
		this.stopAgentClock();
		if (this._agentAbort)
			this._agentAbort.abort();
	},

	async mounted() {
		if (this.mode == 'agent' && this.q)
			this.agentSearch();
		var {hash} = location;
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

const { $refs, href, nextHref, prevHref, keydown, onMode, agentError, agentAnswer, agentHtml, agentItems, toggleAgent, agentPreview, agentRunning, agentElapsed, agentSettled, agentTraceOpen, toggleAgentTrace, agentState } = self.globals;

function agentMarkdownHtml(text) {
	if (!text)
		return '';
	try {
		var md = new MarkdownParser();
		md.build(text);
		return linkLemmaPaths(md.html);
	} catch (e) {
		return escapeAgentHtml(text);
	}
}

function escapeAgentHtml(text) {
	return String(text)
		.replace(/&/g, '&amp;')
		.replace(/</g, '&lt;')
		.replace(/>/g, '&gt;');
}

function linkLemmaPaths(html) {
	return String(html).replace(/<code>([^<]+)<\/code>/g, function (full, inner) {
		var path = inner.trim();
		var module = lemmaModuleOf(path);
		if (!module)
			return full;
		return '<a href="?lemma=' + encodeURIComponent(module) + '"><code>' + inner + '</code></a>';
	});
}

function lemmaModuleOf(path) {
	if (/\.lean$/.test(path))
		return path.replace(/\.lean$/, '').replace(/[\\/]/g, '.');
	if (/^[A-Za-z][\w]*(?:\.[A-Za-z0-9_]{2,})+$/.test(path))
		return path;
	return '';
}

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
	display: contents;
}

.page.has-query .brand {
	padding-top: 10px;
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

.brand.small {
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

.brand .mode {
	margin: 0;
	padding: 0 0.55em 0 0;
	border: none;
	border-radius: 4px;
	background-color: transparent;
	background-image: url("data:image/svg+xml;utf8,<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 12 8'><path fill='none' stroke='%235f6368' stroke-width='1.6' stroke-linecap='round' stroke-linejoin='round' d='M1.2 1.4 6 6.2 10.8 1.4'/></svg>");
	background-repeat: no-repeat;
	background-position: right center;
	background-size: 0.42em;
	font: inherit;
	letter-spacing: inherit;
	color: inherit;
	cursor: pointer;
	appearance: none;
	field-sizing: content;
	vertical-align: baseline;
}

.brand .mode:hover,
.brand .mode:focus {
	background: #f1f3f4;
	outline: none;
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
	margin: 0;
	padding: 0;
	list-style: none;
	min-width: 0;
	max-width: 100%;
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

.agent {
	margin: 0 0 28px;
	text-align: left;
}

.agent h2 {
	margin: 0 0 8px;
	font-size: 14px;
	font-weight: 500;
	color: #202124;
}

.agent-trace {
	margin: 0;
	padding: 0;
	list-style: none;
	--dsh-tertiary: rgb(129, 133, 140);
	--dsh-secondary: rgb(97, 102, 107);
	--dsh-caption: rgb(173, 178, 184);
	--dsh-code: rgb(249, 250, 251);
	--dsh-error: rgb(236, 19, 19);
	--dsh-border: rgba(0, 0, 0, 0.04);
}

.agent-trace > li {
	margin: 0;
}

.dsh-row {
	display: flex;
	align-items: center;
	height: 20px;
	min-width: 0;
	color: var(--dsh-tertiary);
	font-size: 13px;
	line-height: 20px;
	cursor: pointer;
	transition: color 100ms ease;
}

.dsh-row:hover {
	color: var(--dsh-secondary);
}

.dsh-leading {
	position: relative;
	flex: none;
	display: inline-flex;
	align-items: center;
	justify-content: center;
	width: 16px;
	height: 16px;
	margin-right: 6px;
}

.dsh-glyph {
	width: 14px;
	height: 14px;
}

.dsh-icon,
.dsh-chevron {
	transition: opacity 100ms ease;
}

.dsh-chevron {
	position: absolute;
	inset: 0;
	margin: auto;
	opacity: 0;
}

.dsh-row:hover .dsh-icon {
	opacity: 0;
}

.dsh-row:hover .dsh-chevron {
	opacity: 1;
}

.dsh-title {
	flex: none;
}

.dsh-sep {
	flex: none;
	width: 2px;
	height: 2px;
	margin: 0 8px;
	border-radius: 1px;
	background: var(--dsh-caption);
}

.dsh-summary {
	min-width: 0;
	overflow: hidden;
	flex: 1 1 auto;
	text-overflow: ellipsis;
	white-space: nowrap;
}

.dsh-fold[data-error] .dsh-summary {
	color: var(--dsh-error);
}

.dsh-body {
	max-height: 260px;
	margin: 4px 0 4px 4px;
	padding: 12px 16px;
	overflow: auto;
	border: 0.5px solid var(--dsh-border);
	border-radius: 16px;
	background: var(--dsh-code);
	color: #202124;
	font: 400 12px/18px ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
	white-space: pre-wrap;
	overflow-wrap: anywhere;
}

.dsh-body.is-think {
	max-height: none;
	margin: 0;
	padding: 4px 0 4px 22px;
	border: 0;
	border-radius: 0;
	background: transparent;
	color: var(--dsh-secondary);
	font: inherit;
	font-size: 13px;
	line-height: 20px;
}

.dsh-running {
	display: flex;
	align-items: center;
	gap: 6px;
	height: 28px;
	margin-top: 4px;
	color: color-mix(in srgb, rgb(65, 118, 230) 70%, rgb(23, 37, 84));
	font-size: 12px;
	line-height: 22px;
	font-variant-numeric: tabular-nums;
	user-select: none;
}

.dsh-running-icon {
	flex: none;
	width: 14px;
	height: 14px;
}

.dsh-completed {
	display: inline-flex;
	align-items: center;
	height: 36px;
	margin: 0 0 12px;
	padding: 0 14px;
	border: 1px solid rgba(0, 0, 0, 0.1);
	border-radius: 8px;
	background: #fff;
	color: rgb(129, 133, 140);
	font: inherit;
	font-size: 14px;
	line-height: 24px;
	text-align: left;
	cursor: pointer;
	transition: color 100ms ease;
}

.dsh-completed:disabled {
	cursor: default;
}

.dsh-completed:hover:not(:disabled) {
	color: rgb(97, 102, 107);
}

.dsh-duration {
	font-variant-numeric: tabular-nums;
}

.dsh-completed-chevron {
	flex: none;
	width: 14px;
	height: 14px;
	margin-left: 4px;
	transition: transform 100ms ease;
}

.dsh-completed[data-open] .dsh-completed-chevron {
	transform: rotate(180deg);
}

.agent-error {
	margin: 0 0 12px;
	font-size: 14px;
	color: #c5221f;
}

.agent-rule {
	margin: 12px 0;
	border: 0;
	border-top: 1px solid rgba(0, 0, 0, 0.12);
}

.agent-answer {
	font-size: 14px;
	line-height: 1.45;
	color: #202124;
}

.agent-answer :deep(h1),
.agent-answer :deep(h2),
.agent-answer :deep(h3) {
	margin: 14px 0 6px;
	font-size: 16px;
	font-weight: 600;
	line-height: 1.35;
}

.agent-answer :deep(h1:first-child),
.agent-answer :deep(h2:first-child),
.agent-answer :deep(h3:first-child) {
	margin-top: 0;
}

.agent-answer :deep(p),
.agent-answer :deep(li) {
	margin: 0 0 4px;
}

.agent-answer :deep(ul),
.agent-answer :deep(ol) {
	margin: 4px 0 8px;
	padding-left: 1.2em;
}

.agent-answer :deep(code) {
	font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
	font-size: 0.92em;
}

.agent-answer :deep(a) {
	color: #1a0dab;
	text-decoration: none;
}

.agent-answer :deep(a:hover) {
	text-decoration: underline;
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
