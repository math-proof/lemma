<template>
	<form v-if="variant == 'google'" id="search" name=search class="google" method=get :action=action @keydown=keydown @submit=rememberCurrent>
		<div v-if="self.ocrPreview" class="ocr-preview">
			<img :src="self.ocrPreview.image" alt="Original formula screenshot">
			<span aria-hidden="true">⇒</span>
			<span v-if="self.ocrPreview.latex" v-html="self.ocrRendered"></span>
			<span v-else-if="self.readingImage" class="image-search" role="status">
				Reading formula… <button type="button" @click="self.cancelImage">Cancel</button>
			</span>
		</div>
		<div class="bar-row">
			<div class="bar">
				<svg class="icon" viewBox="0 0 24 24" aria-hidden="true">
					<path d="M15.5 14h-.79l-.28-.27a6.471 6.471 0 0 0 1.48-4.24A6.5 6.5 0 1 0 9.5 16c1.61 0 3.09-.59 4.24-1.48l.27.28v.79l5 4.99L20.49 19l-4.99-5zm-6 0C7.01 14 5 11.99 5 9.5S7.01 5 9.5 5 14 7.01 14 9.5 11.99 14 9.5 14z"/>
				</svg>
				<input v-focus tabindex=1 type=text spellcheck=false name=q :value=q :placeholder=placeholder :title=title autocomplete=off @input=input @focus=focusQuery @blur=blurHint>
				<ul v-if="hintOpen" class="latex-hints" role="listbox">
					<li v-for="(hint, i) in hints" :key="hint" :class="{ active: i == hintIndex }" role="option" @mousedown.prevent="acceptHint(i)">{{ hint }}</li>
				</ul>
				<ul v-else-if="historyOpen" class="latex-hints query-history" role="listbox">
					<li v-for="(item, i) in historyShown" :key="item" :class="{ active: i == historyIndex }" role="option" @mousedown.prevent="useHistory(i)">{{ item }}</li>
				</ul>
				<button tabindex=1 class="submit" type=submit>Search</button>
			</div>
			<details class="options">
				<summary title="Tools" aria-label="Tools">
					<svg viewBox="0 0 24 24" width="20" height="20" aria-hidden="true">
						<path d="M19.14 12.94c.04-.3.06-.61.06-.94 0-.32-.02-.64-.07-.94l2.03-1.58a.49.49 0 0 0 .12-.61l-1.92-3.32a.488.488 0 0 0-.59-.22l-2.39.96c-.5-.38-1.03-.7-1.62-.94l-.36-2.54a.484.484 0 0 0-.48-.41h-3.84c-.24 0-.43.17-.47.41l-.36 2.54c-.59.24-1.13.57-1.62.94l-2.39-.96c-.22-.08-.47 0-.59.22L2.74 8.87c-.12.21-.08.47.12.61l2.03 1.58c-.05.3-.09.63-.09.94s.02.64.07.94l-2.03 1.58a.49.49 0 0 0-.12.61l1.92 3.32c.12.22.37.29.59.22l2.39-.96c.5.38 1.03.7 1.62.94l.36 2.54c.05.24.24.41.48.41h3.84c.24 0 .44-.17.47-.41l.36-2.54c.59-.24 1.13-.56 1.62-.94l2.39.96c.22.08.47 0 .59-.22l1.92-3.32c.12-.22.07-.47-.12-.61l-2.01-1.58zM12 15.6c-1.98 0-3.6-1.62-3.6-3.6s1.62-3.6 3.6-3.6 3.6 1.62 3.6 3.6-1.62 3.6-3.6 3.6z"/>
					</svg>
				</summary>
				<div class="panel">
					<div class="mode-block" :class="{ 'is-active': chosenMode == 'path' }">
						<label class="mode-line"><input tabindex=-1 type=radio name=mode value=path :checked="chosenMode == 'path'" @change=chooseMode>path</label>
						<div class="mode-sub">
							<label><input tabindex=-1 type=radio :name="chosenMode == 'path' ? 'pathMatch' : null" value=case :checked="pathMatch == 'case'" @change=choosePath>match case</label>
							<label><input tabindex=-1 type=radio :name="chosenMode == 'path' ? 'pathMatch' : null" value=word :checked="pathMatch == 'word'" @change=choosePath>whole word</label>
							<label><input tabindex=-1 type=radio :name="chosenMode == 'path' ? 'pathMatch' : null" value=regex :checked="pathMatch == 'regex'" @change=choosePath>use regex</label>
							<input v-if="chosenMode == 'path' && pathMatch == 'case'" type=hidden name=caseSensitive value=on>
							<input v-if="chosenMode == 'path' && pathMatch == 'word'" type=hidden name=wholeWord value=on>
							<input v-if="chosenMode == 'path' && pathMatch == 'regex'" type=hidden name=regularExpression value=on>
							<div class="option-row" v-if="chosenMode == 'path'">limit: <input tabindex=1 name=limit :value=limit placeholder=100 @input=setLimit></div>
						</div>
					</div>
					<div class="mode-block" :class="{ 'is-active': chosenMode == 'lean' }">
						<label class="mode-line"><input tabindex=-1 type=radio name=mode value=lean :checked="chosenMode == 'lean'" @change=chooseMode>lean</label>
						<div class="mode-sub">
							<label><input tabindex=-1 type=checkbox value=given :name="chosenMode == 'lean' ? 'section' : null" :checked="sectionList.includes('given')" @change=chooseSection>given</label>
							<label><input tabindex=-1 type=checkbox value=imply :name="chosenMode == 'lean' ? 'section' : null" :checked="sectionList.includes('imply')" @change=chooseSection>imply</label>
							<label><input tabindex=-1 type=checkbox value=proof :name="chosenMode == 'lean' ? 'section' : null" :checked="sectionList.includes('proof')" @change=chooseSection>proof</label>
							<div class="option-row" v-if="chosenMode == 'lean'">limit: <input tabindex=1 name=limit :value=limit placeholder=100 @input=setLimit></div>
						</div>
					</div>
					<div class="mode-block" :class="{ 'is-active': chosenMode == 'latex' }">
						<label class="mode-line"><input tabindex=-1 type=radio name=mode value=latex :checked="chosenMode == 'latex'" @change=chooseMode>latex</label>
						<div class="mode-sub">
							<label><input tabindex=-1 type=checkbox value=given :name="chosenMode == 'latex' ? 'section' : null" :checked="sectionList.includes('given')" @change=chooseLatexSection>given</label>
							<label><input tabindex=-1 type=checkbox value=imply :name="chosenMode == 'latex' ? 'section' : null" :checked="sectionList.includes('imply')" @change=chooseLatexSection>imply</label>
							<label><input tabindex=-1 type=checkbox value=proof :name="chosenMode == 'latex' ? 'section' : null" :checked="sectionList.includes('proof')" @change=chooseLatexSection>proof</label>
							<div class="option-row" v-if="chosenMode == 'latex'">limit: <input tabindex=1 name=limit :value=limit placeholder=100 @input=setLimit></div>
						</div>
					</div>
					<div class="mode-block" :class="{ 'is-active': chosenMode == 'nlp' }">
						<label class="mode-line"><input tabindex=-1 type=radio name=mode value=nlp :checked="chosenMode == 'nlp'" @change=chooseMode>nlp</label>
						<div class="mode-sub" v-if="chosenMode == 'nlp'">
							<div class="option-row">limit: <input tabindex=1 name=limit :value=limit placeholder=100 @input=setLimit></div>
						</div>
					</div>
					<div class="option-row" v-if="replacement != null">
						<input tabindex=1 name=replacement :value=replacement placeholder='input the replacement word' @input=input />
						Replace <button tabindex=1 type=button @click=replace>One</button>/<button tabindex=1 type=button @click=replaceAll>All</button>
					</div>
					<div class="option-row" v-if="!chosenMode">
						limit: <input tabindex=1 name=limit :value=limit placeholder=100 @input=setLimit>
					</div>
				</div>
			</details>
		</div>
		<div v-if="self.ocrError" class="image-search error" role="status">{{ self.ocrError }}</div>
		<input id=submit_query type=submit value=query style="display: none;" />
	</form>
	<form v-else name=search method=post :action=action @keydown=keydown @submit=rememberCurrent>
		<input v-focus tabindex=1 type=text spellcheck=false name=q size=48 :value=q placeholder='input a hint in search of a formula/theorem/axiom' autocomplete=off @input=input @focus=focusQuery @blur=blurHint>
		<ul v-if="hintOpen" class="latex-hints" role="listbox">
			<li v-for="(hint, i) in hints" :key="hint" :class="{ active: i == hintIndex }" role="option" @mousedown.prevent="acceptHint(i)">{{ hint }}</li>
		</ul>
		<ul v-else-if="historyOpen" class="latex-hints query-history" role="listbox">
			<li v-for="(item, i) in historyShown" :key="item" :class="{ active: i == historyIndex }" role="option" @mousedown.prevent="useHistory(i)">{{ item }}</li>
		</ul>
		<br>
		<template v-if="replacement != null" >
			<input v-focus tabindex=1 name=replacement :value=replacement placeholder='input the replacement word' @input=input />
			Replace <button tabindex=1 type=button @click=replace>One</button>/<button tabindex=1 type=button @click=replaceAll>All</button>
			<br>
		</template>

		<input tabindex=-1 type=checkbox name=caseSensitive :checked=caseSensitive><u>C</u>ase
			
		<input tabindex=-1 type=checkbox name=wholeWord :checked=wholeWord><u>W</u>holeWord
		
		<input tabindex=-1 type=checkbox name=regularExpression :checked=regularExpression><u>R</u>egex
		
		<input tabindex=-1 type=checkbox name=lean :checked=lean @change=change><u>L</u>ean

		<input tabindex=-1 type=checkbox name=docstring :checked=docstring><u>d</u>ocstring
		<br>
		limit: <input tabindex=1 name=limit :value=limit placeholder='100' @input=input />
		<input id=submit_query type=submit value=query style="display: none;" />
	</form>
</template>

<script setup>
import Vue from "../js/vue.js";
import { katex } from "../js/katex.js";

const emit = defineEmits(['preview-change', 'search-pending', 'search-results']);

console.log('import searchForm.vue');

const props = defineProps(['q', 'mode', 'caseSensitive', 'wholeWord', 'regularExpression', 'docstring', 'lean', 'section', 'replacement', 'limit', 'variant']);

const self = new Vue({
	props,

		data() {
		return {
			hints: [],
			hintIndex: 0,
			hintOpen: false,
			pickedMode: null,
			pickedPath: null,
			pickedSections: null,
			queryHistory: [],
			historyShown: [],
			historyOpen: false,
			historyIndex: 0,
			readingImage: false,
			ocrError: '',
			ocrPreview: null,
		};
	},

	watch: {
		readingImage(pending) {
			emit('search-pending', pending);
		},
		ocrPreview(preview, previous) {
			if (previous) URL.revokeObjectURL(previous.image);
			emit('preview-change', !!preview);
		},
	},

	computed: {
		ocrRendered() {
			return katex.renderToString(this.ocrPreview.latex, {
				throwOnError: false, strict: false, trust: false, displayMode: true,
			});
		},
		user() {
			return axiom_user();
		},

		sectionList() {
			if (this.pickedSections)
				return this.pickedSections;
			var raw = String(this.section || (this.chosenMode == 'latex' ? '' : 'imply'));
			return raw.split(',').map((name) => name.trim()).filter(Boolean);
		},

		/** The mode radio that matches this result. A home page with no query leaves it empty. */
		chosenMode() {
			if (this.pickedMode != null)
				return this.pickedMode;
			var named = typeof getParameterByName == 'function' ? String(getParameterByName('mode') || '') : '';
			if (named == 'word')
				named = 'nlp';
			if (named != 'path' && named != 'lean' && named != 'nlp' && named != 'latex')
				named = this.q ? String(this.mode || '') : '';
			if (named == 'path' || named == 'lean' || named == 'nlp' || named == 'latex')
				return named;
			return '';
		},

		/** Path match radios. Regex is the default. */
		pathMatch() {
			if (this.pickedPath)
				return this.pickedPath;
			if (this.caseSensitive)
				return 'case';
			if (this.wholeWord)
				return 'word';
			return 'regex';
		},

		placeholder() {
			if (this.q && this.mode == 'nlp')
				return 'search a docstring sentence, e.g. 悬链线';
			if (this.q && this.mode == 'path')
				return 'search a path token, e.g. Cosh';
			if (this.q && this.mode == 'latex')
				return 'search raw latex, e.g. a^{2}+b^{2}';
			if (this.q)
				return 'search a latex structure, e.g. a²+b²';
			switch (document.documentElement.lang) {
				case 'zh':
					return '支持搜索：路径名、Lean 代码、LaTeX 公式、自然语言、Ctrl+V公式截图';
				case 'fr':
					return 'Recherche par chemin, code Lean, formule LaTeX, langage naturel ou capture de formule (Ctrl+V)';
				default:
					return 'Search by path, Lean code, LaTeX formula, natural language or formula screenshot (Ctrl+V)';
			}
		},

		/** Tooltip: the latex commands this box accepts, one `command => symbol` per line. */
		title() {
			var commands = [
				['\\sqrt', '√'],
				['\\sum', '∑'],
				['\\int', '∫'],
				['\\prod', '∏'],
				['\\McB', 'ℬ'],
				['\\MfD', '𝔇'],
				['\\bbP', 'ℙ'],
				['\\b0', '𝟎'],
				['\\pi', 'π'],
				['\\in', '∈'],
				['\\ge', '≥'],
				['\\le', '≤'],
				['\\ne', '≠'],
				['\\subset', '⊂'],
				['\\supset', '⊃'],
				['\\^2', '²'],
				['\\^m', 'ᵐ'],
				['\\cup', '∪'],
				['\\cap', '∩'],
				['\\union', '∪'],
				['\\inter', '∩'],
			];
			return commands.map(([command, symbol]) => `${command} => ${symbol}`).join('\n');
		},

		action() {
			return `/${this.user}/`;
		},
	},

	methods: {
		cancelImage() {
			if (this.readingImage && !this.ocrPreview?.latex)
				this.ocrPreview = null;
			this._ocr?.abort();
			this._ocr = null;
			this.readingImage = false;
			this.ocrError = '';
		},

		async pasteImage(event) {
			const input = this.qInput();
			if (!input || event.defaultPrevented || event.target !== input &&
				(event.target.isContentEditable || event.target.closest?.('input, textarea, select, [role=textbox]')))
				return;
			const image = Array.from(event.clipboardData?.files || []).find(file => file.type.startsWith('image/'));
			if (!image) return;
			event.preventDefault();
			if (this.readingImage) return;
			this.ocrPreview = null;
			this.ocrError = '';
			this.historyOpen = false;
			this.closeHints();
			this._hintSeq = (this._hintSeq || 0) + 1;
			if (image.size > 10 * 1024 * 1024) {
				this.ocrError = 'Paste an image smaller than 10 MiB.';
				return;
			}
			const controller = this._ocr = new AbortController();
			const original = URL.createObjectURL(image);
			this.ocrPreview = { image: original, latex: '' };
			this.readingImage = true;
			try {
				const body = await formulaImage(image);
				if (controller.signal.aborted) return;
				const response = await fetch(this.action + 'ocr', {method: 'POST', body, signal: controller.signal});
				const result = await response.json().catch(() => null);
				if (controller.signal.aborted) return;
				if (!response.ok || !result) {
					this.ocrError = result?.detail || 'Image search is unavailable. Please try again.';
					return;
				}
				const query = result.latex?.replace(/[\r\n]+/g, ' ').trim();
				if (!query) {
					this.ocrError = 'No formula recognized. Try a tighter crop.';
					return;
				}
				this.pickedMode = 'latex';
				this.applyHistoryText(query);
				this.ocrPreview.latex = query;
				await this.$nextTick();
				if (controller.signal.aborted) return;
				if (result.truncated) {
					this.ocrError = 'Only part of the formula was recognized. Edit it or paste a smaller crop.';
					input.focus();
					this.historyOpen = false;
					return;
				}
				// Keep the same image, header and input mounted while the results load.
				const url = new URL(input.form.action);
				url.search = new URLSearchParams(new FormData(input.form));
				try {
					const response = await fetch(url, {
						headers: { Accept: 'application/json' }, signal: controller.signal,
					});
					const payload = await response.json();
					if (controller.signal.aborted) return;
					if (!response.ok || !Array.isArray(payload?.data))
						throw new Error('Invalid search response');
					this.queryHistory = rememberQuery(query);
					emit('search-results', url, payload);
				} catch {
					if (!controller.signal.aborted) input.form.requestSubmit();
				}
			} catch {
				if (!controller.signal.aborted)
					this.ocrError = 'Could not read the image. Try pasting a PNG or JPEG.';
			} finally {
				if (this._ocr === controller) {
					if (!this.ocrPreview?.latex)
						this.ocrPreview = null;
					this._ocr = null;
					this.readingImage = false;
				}
			}
		},

		input(event) {
			this.cancelImage();
			const el = event.target;
			this.setAttribute(el.name, el.value);
			if (el.name != 'q')
				return;
			if (!el.value.trim())
				this.ocrPreview = null;
			if (!this.latexHintsOn()) {
				this.closeHints();
				this.refreshHistory();
				return;
			}
			const token = latexToken(el);
			if (token) {
				this.historyOpen = false;
				this.scheduleLatexHint(token);
				return;
			}
			this.commitTerminatedAlias(el);
			if (!this.hintOpen)
				this.refreshHistory();
		},

		/** Latex aliases only. Path and nlp search stay plain text. */
		latexHintsOn() {
			return this.mode != 'nlp' && this.mode != 'path';
		},

		qInput() {
			return this.$el?.querySelector('input[name=q]');
		},

		closeHints() {
			this.hintOpen = false;
			this.hints = [];
			this.hintIndex = 0;
		},

		blurHint() {
			setTimeout(() => {
				this.closeHints();
				this.historyOpen = false;
			}, 0);
		},

		focusQuery() {
			const input = this.qInput();
			this._historyDraft = input ? input.value : '';
			this.refreshHistory();
		},

		refreshHistory() {
			if (this.hintOpen) {
				this.historyOpen = false;
				return;
			}
			const input = this.qInput();
			const text = String(input ? input.value : this.q || '');
			const needle = text.trim().toLowerCase();
			const shown = (needle
				? this.queryHistory.filter((item) => item.toLowerCase().includes(needle) && item !== text)
				: this.queryHistory
			).slice(0, 12);
			this.historyShown = shown;
			this.historyOpen = shown.length > 0;
			if (this.historyIndex >= shown.length)
				this.historyIndex = 0;
		},

		rememberCurrent() {
			this.cancelImage();
			const input = this.qInput();
			this.queryHistory = rememberQuery(input ? input.value : this.q);
		},

		applyHistoryText(text) {
			const input = this.qInput();
			if (!input) return;
			this.setAttribute('q', text);
			input.value = text;
			if (!text.trim())
				this.ocrPreview = null;
		},

		useHistory(index) {
			const item = this.historyShown[index];
			const input = this.qInput();
			if (item == null || !input) return;
			this.applyHistoryText(item);
			this.historyOpen = false;
			this.queryHistory = rememberQuery(item);
			if (input.form && input.form.requestSubmit)
				input.form.requestSubmit();
			else if (input.form)
				input.form.submit();
		},

		scheduleLatexHint(token) {
			if (this._hintTimer) clearTimeout(this._hintTimer);
			const seq = (this._hintSeq = (this._hintSeq || 0) + 1);
			this._hintTimer = setTimeout(() => {
				this._hintTimer = null;
				this.loadLatexHints(token, seq, false);
			}, 80);
		},

		/** A character that ends a latex alias, same set as the editor. The alias commits and this character stays. */
		commitTerminatedAlias(el) {
			const value = el.value || '';
			const caret = el.selectionStart ?? value.length;
			const ch = caret > 0 ? value[caret - 1] : '';
			if (!COMMIT_CHAR.has(ch)) {
				this.closeHints();
				return;
			}
			const matched = value.slice(0, caret - 1).match(/\\[\w.|<>=^~{}+\p{Script=Greek}-]+$/u);
			if (!matched) {
				this.closeHints();
				return;
			}
			const token = {
				hint: matched[0].slice(1),
				start: caret - 1 - matched[0].length,
				end: caret - 1,
				value,
			};
			const seq = (this._hintSeq = (this._hintSeq || 0) + 1);
			this.loadLatexHints(token, seq, true);
		},

		loadLatexHints(token, seq, terminated) {
			const body = new URLSearchParams();
			body.set('sql', latexHintSql(token.hint));
			fetch('request/execute', {
				method: 'POST',
				headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
				body,
			}).then((response) => response.ok ? response.json() : []).then((rows) => {
				if (seq != this._hintSeq) return;
				const input = this.qInput();
				if (!input || input.value.slice(token.start, token.end) != '\\' + token.hint)
					return;
				const live = { ...token, value: input.value };
				const list = (Array.isArray(rows) ? rows : []).map((row) => Array.isArray(row) ? row[0] : row).filter((v) => v != null && v !== '');
				const symbol = list.find((item) => !String(item).startsWith('\\'));
				if (symbol && (list.length == 1 || terminated)) {
					this.applyHint(input, live, symbol, '');
					this.closeHints();
					return;
				}
				if (!list.length || terminated) {
					this.closeHints();
					return;
				}
				this.hints = list;
				this.hintIndex = 0;
				this.hintOpen = true;
			}).catch(() => {});
		},

		acceptHint(index) {
			const input = this.qInput();
			const live = input && latexToken(input);
			const label = this.hints[index];
			if (!input || !live || label == null)
				return;
			this.applyHint(input, live, label, '');
			this.closeHints();
			const token = latexToken(input);
			if (token)
				this.scheduleLatexHint(token);
		},

		applyHint(input, token, label, suffix) {
			const next = token.value.slice(0, token.start) + label + suffix + token.value.slice(token.end);
			const pos = token.start + label.length + suffix.length;
			this.setAttribute('q', next);
			input.value = next;
			input.setSelectionRange(pos, pos);
			input.focus();
		},

		chooseMode(event) {
			this.pickedMode = event.target.value;
		},

		choosePath(event) {
			this.pickedPath = event.target.value;
			if (this.chosenMode != 'path')
				this.pickedMode = 'path';
		},

		chooseSection(event) {
			this.pickSection(event, 'lean');
		},

		chooseLatexSection(event) {
			this.pickSection(event, 'latex');
		},

		pickSection(event, mode) {
			var value = event.target.value;
			var current = this.sectionList.slice();
			if (event.target.checked) {
				if (!current.includes(value))
					current.push(value);
			} else {
				current = current.filter((name) => name != value);
			}
			this.pickedSections = current;
			if (this.chosenMode != mode)
				this.pickedMode = mode;
		},

		setLimit(event) {
			this.setAttribute('limit', event.target.value);
		},

		change(event) {
			var {name, checked} = event.target;
			this.setAttribute(name, checked);
			if (name == 'lean' && checked)
				this.clearSearchOptions();
		},

		clearSearchOptions() {
			for (var name of ['caseSensitive', 'wholeWord', 'regularExpression', 'docstring'])
				this.setAttribute(name, false);
		},

		keydown(event) {
			if (this.historyOpen && !this.hintOpen && event.target && event.target.name == 'q' && !event.altKey && !event.ctrlKey && !event.metaKey) {
				if (event.key == 'ArrowDown' || event.key == 'ArrowUp') {
					const step = event.key == 'ArrowDown' ? 1 : -1;
					const n = this.historyShown.length;
					this.historyIndex = (this.historyIndex + step + n) % n;
					this.applyHistoryText(this.historyShown[this.historyIndex]);
					event.preventDefault();
					return;
				}
				if (event.key == 'Escape') {
					this.applyHistoryText(this._historyDraft || '');
					this.historyOpen = false;
					event.preventDefault();
					return;
				}
			}
			if (this.hintOpen && event.target && event.target.name == 'q' && !event.altKey && !event.ctrlKey && !event.metaKey) {
				if (event.key == 'ArrowDown') {
					this.hintIndex = (this.hintIndex + 1) % this.hints.length;
					event.preventDefault();
					return;
				}
				if (event.key == 'ArrowUp') {
					this.hintIndex = (this.hintIndex + this.hints.length - 1) % this.hints.length;
					event.preventDefault();
					return;
				}
				if (event.key == 'Escape') {
					this.closeHints();
					event.preventDefault();
					return;
				}
				if (event.key == 'Enter' || event.key == 'Tab') {
					this.acceptHint(this.hintIndex);
					event.preventDefault();
					return;
				}
			}
			if (event.altKey){
				switch(event.key){
				case 'c':
					this.setAttribute('caseSensitive', !this.caseSensitive);
					break;
				case 'w':
					this.setAttribute('wholeWord', !this.wholeWord);
					break;
				case 'r':
					this.setAttribute('regularExpression', !this.regularExpression);
					break;
				case 'l': {
					var lean = !this.lean;
					this.setAttribute('lean', lean);
					if (lean)
						this.clearSearchOptions();
					break;
				}
				case 'd':
					this.setAttribute('docstring', !this.docstring);
					break;
				}
			}
		},

		replace(event) {
			const proxy = this.$$instance?.parent?.proxy;
			(this.$parent.replace || proxy?.replace)?.call(proxy ?? this.$parent, event);
			event.preventDefault();
		},

		replaceAll(event) {
			const proxy = this.$$instance?.parent?.proxy;
			(this.$parent.replaceAll || proxy?.replaceAll)?.call(proxy ?? this.$parent, event);
			event.preventDefault();
		},

		focus() {
			this.$el.querySelector('input[name=q]').focus();
		},
	},

	mounted() {
		this.queryHistory = this.q ? rememberQuery(this.q) : readQueryHistory();
		this.onPointerDown = (event) => {
			const target = event.target;
			const input = this.qInput();
			// Suggestion rows keep the popup open on pointerdown: their click is
			// handled by mousedown, and removing them here would break selection.
			const inPopup = this.$el?.contains(target) && target.closest?.('.latex-hints');
			if (target !== input && !inPopup) {
				this.closeHints();
				this.historyOpen = false;
				// Clicking a non-focusable part of the page can leave the input
				// focused, so blur explicitly; history reopens on the next focus.
				if (input && document.activeElement === input) input.blur();
			}
			const options = this.$el?.querySelector('details.options');
			if (!options?.open || options.contains(target))
				return;
			options.open = false;
		};
		document.addEventListener('pointerdown', this.onPointerDown);
		if (this.variant === 'google')
			document.addEventListener('paste', this.pasteImage);
	},

	unmounted() {
		if (this.ocrPreview) URL.revokeObjectURL(this.ocrPreview.image);
		document.removeEventListener('paste', this.pasteImage);
		this.cancelImage();
		document.removeEventListener('pointerdown', this.onPointerDown);
	},

	directives: {
		focus: {
			mounted(el) {
				el.focus();
			},
		},
	},
});

async function formulaImage(file) {
	const image = await createImageBitmap(file);
	try {
		const maxBytes = 4 * 1024 * 1024;
		// Leave at least 16 white pixels on each side, aligned to the encoder stride.
		const padded = size => Math.ceil((size + 32) / 32) * 32;
		let scale = Math.min(1, (16384 - 32) / Math.max(image.width, image.height));
		while (padded(image.width * scale) * padded(image.height * scale) > 4000000)
			scale *= Math.sqrt(4000000 / (padded(image.width * scale) * padded(image.height * scale)));
		const width = Math.max(1, Math.floor(image.width * scale));
		const height = Math.max(1, Math.floor(image.height * scale));
		const canvas = document.createElement('canvas');
		canvas.width = padded(width);
		canvas.height = padded(height);
		const context = canvas.getContext('2d');
		context.fillStyle = 'white';
		context.fillRect(0, 0, canvas.width, canvas.height);
		context.imageSmoothingQuality = 'high';
		context.drawImage(image, Math.floor((canvas.width - width) / 2), Math.floor((canvas.height - height) / 2), width, height);
		const blob = type => new Promise(resolve => canvas.toBlob(resolve, type, 0.9));
		const png = await blob('image/png');
		if (png && png.size <= maxBytes) return png;
		const jpeg = await blob('image/jpeg');
		if (!jpeg || jpeg.size > maxBytes) throw new Error('Image conversion failed');
		return jpeg;
	} finally {
		image.close();
	}
}

/** `\sq` at the caret → `{ hint: 'sq', start, end, value }`. */
function latexToken(el) {
	const value = el.value || '';
	const caret = el.selectionStart ?? value.length;
	const matched = value.slice(0, caret).match(/\\[\w.|<>=^~{}+\p{Script=Greek}-]+$/u);
	if (!matched) return null;
	return {
		hint: matched[0].slice(1),
		start: caret - matched[0].length,
		end: caret,
		value,
	};
}

/** Same characters that accept a latex hit in the editor. The alias is committed and the character stays. */
const COMMIT_CHAR = new Set([' ', '+', '-', '*', '/', '=', '<', '>', '(', ')', '[', ']', '{', '}', ',', ';', ':']);

/** Same alias query as the editor hint, without SQL comments. */
function latexHintSql(hint) {
	const h = String(hint).replace(/["\\]/g, '');
	return `
with _t as (
  select unicode, jt.latex
  from unicode
  cross join json_table(latex, '$[*]' COLUMNS (latex varchar(255) PATH '$')) as jt
  where jt.latex like binary "${h}%"
),
_longer as (
  select 1 as yes from _t
  where char_length(latex) > char_length("${h}")
  limit 1
)
select unicode from _t
where latex = binary "${h}" and not exists (select 1 from _longer)
union all
select unicode from _t
where latex = binary "${h}" and exists (select 1 from _longer)
union all
select case when (select count(*) from _t) > 1 then concat('\\\\', _t.latex) else unicode end
from _t
where latex != binary "${h}"
order by char_length(unicode)
limit 20`;
}

const HISTORY_KEY = 'lean.search.history';
const HISTORY_MAX = 30;

function readQueryHistory() {
	try {
		const raw = JSON.parse(localStorage.getItem(HISTORY_KEY) || '[]');
		if (!Array.isArray(raw)) return [];
		return raw.map((item) => String(item)).filter((item) => item.trim());
	} catch {
		return [];
	}
}

function rememberQuery(q) {
	const text = String(q || '').trim();
	if (!text) return readQueryHistory();
	const list = [text, ...readQueryHistory().filter((item) => item !== text)].slice(0, HISTORY_MAX);
	try { localStorage.setItem(HISTORY_KEY, JSON.stringify(list)); } catch { /* private mode */ }
	return list;
}

const { action, keydown, input, change, replace, replaceAll, sectionList, chosenMode, pathMatch, chooseMode, choosePath, chooseSection, chooseLatexSection, setLimit, placeholder, title, hints, hintIndex, hintOpen, acceptHint, historyOpen, historyShown, historyIndex, useHistory, focusQuery, rememberCurrent } = self.globals;
</script>

<style scoped>
form[name=search]:not(.google) {
	position: relative;
	float: right;
}

form.google {
	width: 100%;
	margin-left: 0;
}

.ocr-preview {
	display: flex;
	align-items: center;
	gap: 1rem;
	overflow-x: auto;
	margin-bottom: .75rem;
	font-size: 1.25rem;
}
.ocr-preview img {
	flex: none;
	max-width: 48%;
	max-height: 10rem;
	object-fit: contain;
}
form.google .bar-row {
	display: flex;
	align-items: center;
	gap: 10px;
}

.image-search {
	margin: 8px 16px 0;
	color: #526079;
	font: 13px/1.5 Arial, sans-serif;
}
.ocr-preview .image-search { margin: 0; }
.image-search.error { color: #a72a25; }
.image-search button {
	border: none;
	background: transparent;
	color: #185abc;
	cursor: pointer;
}

form.google .bar {
	position: relative;
	flex: 1;
	min-width: 0;
	display: flex;
	align-items: center;
	gap: 8px;
	height: 46px;
	padding: 0 8px 0 14px;
	border: 1px solid #dfe1e5;
	border-radius: 24px;
	background: #fff;
	transition: box-shadow .15s, border-color .15s;
}

form.google .bar:hover,
form.google .bar:focus-within {
	border-color: rgba(223, 225, 229, 0);
	box-shadow: 0 1px 6px rgba(32, 33, 36, .28);
}

form.google .icon {
	width: 20px;
	height: 20px;
	flex: none;
	fill: #9aa0a6;
}

.latex-hints {
	position: absolute;
	z-index: 30;
	top: calc(100% + 4px);
	left: 0;
	min-width: 8em;
	max-height: 240px;
	margin: 0;
	padding: 4px 0;
	overflow: auto;
	list-style: none;
	border: 1px solid #dadce0;
	border-radius: 8px;
	background: #fff;
	box-shadow: 0 4px 16px rgba(32, 33, 36, .2);
	font: 14px/1.4 Consolas, monospace;
	color: #202124;
}

form:not(.google) .latex-hints {
	position: absolute;
	right: 0;
}

.latex-hints li {
	padding: 4px 12px;
	cursor: pointer;
}

.latex-hints li.active,
.latex-hints li:hover {
	background: #e8f0fe;
}

.query-history {
	right: 0;
	font-family: Arial, sans-serif;
}

.query-history li {
	overflow: hidden;
	white-space: nowrap;
	text-overflow: ellipsis;
}

form.google input[name=q] {
	flex: 1;
	min-width: 0;
	border: 0;
	outline: 0;
	background: transparent;
	font: 16px/1.4 Arial, sans-serif;
	color: #202124;
}

form.google .submit {
	flex: none;
	padding: 8px 18px;
	border: 1px solid #f8f9fa;
	border-radius: 18px;
	background: #f8f9fa;
	color: #3c4043;
	font: 14px Arial, sans-serif;
	cursor: pointer;
}

form.google .submit:hover {
	border-color: #dadce0;
	box-shadow: 0 1px 1px rgba(0, 0, 0, .1);
}

form.google .options {
	position: relative;
	flex: none;
}

form.google .options summary {
	display: flex;
	align-items: center;
	justify-content: center;
	width: 40px;
	height: 40px;
	border-radius: 50%;
	color: #5f6368;
	cursor: pointer;
	list-style: none;
}

form.google .options summary::-webkit-details-marker {
	display: none;
}

form.google .options summary:hover {
	background: #f1f3f4;
}

form.google .options[open] summary {
	background: #e8f0fe;
	color: #1a73e8;
}

form.google .panel {
	position: absolute;
	top: 48px;
	right: 0;
	z-index: 20;
	width: 240px;
	max-width: calc(100vw - 40px);
	padding: 12px 14px;
	border: 1px solid #dadce0;
	border-radius: 8px;
	background: #fff;
	box-shadow: 0 4px 16px rgba(32, 33, 36, .2);
	font: 13px Arial, sans-serif;
	color: #202124;
}

form.google .mode-block + .mode-block {
	margin-top: 10px;
}

form.google .mode-line {
	font-weight: 500;
}

form.google .mode-sub {
	display: flex;
	flex-direction: column;
	align-items: flex-start;
	gap: 6px;
	margin: 6px 0 0 22px;
}

form.google .mode-sub .option-row {
	margin-top: 2px;
}

form.google .option-row {
	display: flex;
	flex-wrap: wrap;
	align-items: center;
	gap: 12px;
	margin-top: 8px;
}

form.google .option-row:first-child {
	margin-top: 0;
}

form.google .option-title {
	font-weight: 500;
	color: #202124;
}

form.google label {
	display: inline-flex;
	align-items: center;
	gap: 4px;
}

/* A checked option of a mode that is not the current search reads as gray. */
form.google .panel .mode-block:not(.is-active) .mode-sub label:has(input:checked) {
	color: #9aa0a6;
}

form.google .panel .mode-block:not(.is-active) .mode-sub input:checked {
	accent-color: #9aa0a6;
}

form.google input[name=limit] {
	width: 64px;
}
</style>
