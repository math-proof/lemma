<template>
	<div v-if="enabled" class="panel-host" :class="{ maximized: panelMaximized }" v-show="panelOpen">
		<span :ref="$refs.termClip" v-clipboard :data-clipboard-text="termSelectionText" class="term-clip"></span>
		<div class="panel-sash" :class="{ active: panelResizing }" @mousedown="startPanelResize"></div>
		<div class="panel" :class="{ maximized: panelMaximized }" :style="panelMaximized ? null : { height: panelHeight + 'px' }">
		<div class="panel-header">
			<div class="panel-tabs">
				<button class="panel-tab" :class="{active: !self.debugOpen}" :aria-pressed="!self.debugOpen" @click="self.showTerminal" title="Terminal (Ctrl+`)">Terminal</button>
				<button class="panel-tab" :class="{active: self.debugOpen}" :aria-pressed="self.debugOpen" @click="self.showDebug" title="Debug Console (Ctrl+Shift+Enter / ⌘⇧Enter)">Debug Console</button>
			</div>
			<div class="panel-actions">
				<button v-if="!self.debugOpen" class="panel-act" title="New Terminal (Ctrl+Shift+`)" @click="newTerminal"><span class="codicon codicon-add" aria-hidden="true"></span></button>
				<button v-if="!self.debugOpen" class="panel-act" title="Kill Terminal" @click="clearTerminal"><span class="codicon codicon-trash" aria-hidden="true"></span></button>
				<button class="panel-act" :title="panelMaximized ? 'Restore Panel Size' : 'Maximize Panel Size'" @click="togglePanelMaximized"><span class="codicon" :class="panelMaximized ? 'codicon-screen-normal' : 'codicon-screen-full'" aria-hidden="true"></span></button>
				<button class="panel-act" title="Close Panel (Ctrl+J)" @click="closePanel"><span class="codicon codicon-close" aria-hidden="true"></span></button>
			</div>
		</div>
		<div v-show="!self.debugOpen" class="panel-body" @click="focusTerminalInput">
			<div class="xterm-host"><div class="term-gutter"></div></div>
			<div v-if="termConnecting" class="term-connecting">Connecting terminal…</div>
		</div>
		<div v-show="self.debugOpen" class="debug-console">
			<div class="debug-log" role="log">
				<div v-for="(item, i) in self.inspections" :key="i" class="inspection">
					<small>{{ item.path }} · Ln {{ item.line }}, Col {{ item.column }}</small>
					<div>› {{ item.expression }}</div>
					<div v-if="item.pending">Checking with Lean…</div>
					<div v-else-if="item.error" class="debug-error">{{ item.error }}</div>
					<div v-else class="debug-type">{{ item.normalized }}</div>
				</div>
			</div>
			<form class="debug-prompt" @submit.prevent="self.inspectType">
				<span aria-hidden="true">›</span>
				<textarea v-model="self.expression" aria-label="Lean expression" autocomplete="off" spellcheck="false"
					rows="1" placeholder="Enter a Lean expression from the active file (↑↓ for history)"
					@input="self.historyIndex = -1" @keydown.stop="self.debugKey"></textarea>
			</form>
		</div>
		</div>
	</div>
</template>

<script setup>
import Vue from "../js/vue.js";
import axios from 'axios';
import { clipboard } from "../js/clipboard.js";
import { Terminal } from '@xterm/xterm';
import { FitAddon } from 'xterm-addon-fit';
import '@xterm/xterm/css/xterm.css';

const props = defineProps({
});

/* ---- terminal file links -------------------------------------------------
   Compiler diagnostics print `relative/path.lean:15:111: error: ...`, and build
   logs print plain folder paths (`-L /home/.../proofwidgets`). We detect both,
   validate the path against the repo (via the same exists API the Explorer
   uses), and underline it like VSCode. Ctrl/Cmd+click opens a file at that
   line/column, or focuses a folder in the Explorer sidebar. */
const FILE_LINK_RE = /(?<lead>^|[\s"'(<\[]|[:=])(?<path>[^\s:'"()<>[\]{}|,;=$`]+(?:\/[^\s:'"()<>[\]{}|,;=$`]+)*)(?::(?<line>\d+)(?::(?<col>\d+))?)?(?=[:\s)\]},;"'`]|$)/g;

function normalizePosix(p) {
	const parts = [];
	for (const seg of String(p || '').split('/')) {
		if (!seg || seg === '.') continue;
		if (seg === '..') {
			if (!parts.length) return null;
			parts.pop();
		} else {
			parts.push(seg);
		}
	}
	return parts.join('/');
}

function homeFromRepoRoot(root) {
	const m = String(root || '').match(/^\/(?:home|Users)\/[^/]+(?=\/|$)/);
	return m ? m[0] : '';
}

/* Convert a printed path (absolute, ~-relative, or cwd-relative) to a
   repo-relative path accepted by api/git/file.json. `cwdRel` is the shell's
   current directory relative to the repo, when the prompt exposed it.
   Returns several candidates because `cd subdir` makes output paths relative
   to that subdir while the last prompt may still show the pre-`cd` directory. */
function terminalPathCandidates(raw, cwdRel, repoRoot) {
	const root = String(repoRoot || '').replace(/\/+$/, '');
	const rootRel = root ? normalizePosix(root.replace(/^\/+/, '')) : null;
	if (!rootRel) return [];
	let abs = null;
	if (raw.startsWith('/')) abs = raw;
	else if (raw === '~' || raw.startsWith('~/')) {
		const home = homeFromRepoRoot(root);
		if (!home) return [];
		abs = home + '/' + raw.slice(1).replace(/^\/+/, '');
	}
	if (abs != null) {
		const absRel = normalizePosix(abs.replace(/^\/+/, ''));
		if (!absRel || absRel === rootRel || !absRel.startsWith(rootRel + '/')) return [];
		return [absRel.slice(rootRel.length + 1)];
	}
	const clean = raw.replace(/^\.\//, '');
	const out = [];
	const push = (rel) => {
		const norm = normalizePosix(rel);
		if (norm && !out.includes(norm)) out.push(norm);
	};
	if (cwdRel) push(cwdRel + '/' + clean);
	push(clean);
	return out;
}

/* Extract the cwd from the bash PS1 text ("user@host:~/github/lean$ cmd"). */
function cwdFromPromptText(text, repoRoot) {
	const m = String(text || '').match(/^[\w.-]+@[\w.-]+:(.*?)\$(?:\s|$)/);
	if (!m) return null;
	let cwd = m[1];
	if (cwd === '~') return '';
	if (cwd.startsWith('~/')) {
		const home = homeFromRepoRoot(repoRoot);
		if (!home) return null;
		cwd = home + '/' + cwd.slice(2);
	}
	if (cwd.startsWith('/')) {
		const root = String(repoRoot || '').replace(/\/+$/, '');
		if (!root) return null;
		const rootRel = normalizePosix(root.replace(/^\/+/, ''));
		const cwdRel = normalizePosix(cwd.replace(/^\/+/, ''));
		if (cwdRel === rootRel) return '';
		if (cwdRel && cwdRel.startsWith(rootRel + '/')) return cwdRel.slice(rootRel.length + 1);
		return null; // shell is outside the repo; the file API cannot serve it
	}
	return null;
}

const self = new Vue({
	props,

	directives: {
		clipboard,
	},

	$refs: {
		termClip: null,
	},

	data() {
		return {
			enabled: false,
			readOnly: true,
			termConnecting: false,
			// Latest xterm selection; right-click copies it via the hidden v-clipboard span.
			termSelectionText: '',
			// Absolute repo root reported by the server; used to turn absolute
			// and ~-relative diagnostic paths into repo-relative API paths.
			repoRoot: '',
			// Real PTY terminal (xterm.js). Instances live on non-reactive
			// instance props: this._xterm, this._fit, this._ws.
			// Bottom-panel layout state (Ctrl+J / Ctrl+`).
			panelOpen: false,
			debugOpen: false,
			expression: '',
			inspections: [],
			historyIndex: -1,
			historyDraft: '',
			panelHeight: 220,
			panelResizing: false,
			panelMaximized: false,
		};
	},

	watch: {
		panelHeight() { this.scheduleFit(); },
		panelMaximized() { this.scheduleFit(); },
		panelOpen(open) {
			if (open) this.$nextTick(() => this.ensureTerminal());
			else this.destroyTerminal();
		},
	},

	async mounted() {
		this._onWindowResize = () => this.scheduleFit();
		this._onPageVisibility = () => this.onPageVisibility();
		this._onWindowFocus = () => this.onPageVisibility();
		window.addEventListener('resize', this._onWindowResize);
		window.addEventListener('focus', this._onWindowFocus);
		document.addEventListener('visibilitychange', this._onPageVisibility);
		try {
			const { data } = await axios.get('api/terminal/info.json');
			this.readOnly = data?.readOnly !== false;
			this.enabled = !this.readOnly && data?.enabled === true;
			this.repoRoot = data?.cwd || '';
		} catch {
			this.enabled = false;
		} finally {
			if (this.enabled && this.panelOpen) this.$nextTick(() => this.ensureTerminal());
		}
	},

	unmounted() {
		window.removeEventListener('resize', this._onWindowResize);
		window.removeEventListener('focus', this._onWindowFocus);
		document.removeEventListener('visibilitychange', this._onPageVisibility);
		if (this._fitT) { clearTimeout(this._fitT); this._fitT = null; }
		if (this._terminalResumeFrame != null) cancelAnimationFrame(this._terminalResumeFrame);
		this.destroyTerminal();
	},

	methods: {
		debugKey(event) {
			if (event.shiftKey || event.isComposing) return;
			if (event.key === 'ArrowUp' || event.key === 'ArrowDown') {
				if (event.ctrlKey || event.altKey || event.metaKey) return;
				const input = event.target;
				const up = event.key === 'ArrowUp';
				// Keep vertical caret movement inside multiline expressions.
				if (input.selectionStart !== input.selectionEnd) return;
				const pos = input.selectionStart;
				if (up ? input.value.slice(0, pos).includes('\n') : input.value.slice(pos).includes('\n')) return;
				const entries = this.inspections;
				if (!entries.length || (!up && this.historyIndex === -1)) return;
				event.preventDefault();
				if (this.historyIndex === -1) this.historyDraft = this.expression;
				let next = this.historyIndex === -1 ? entries.length : this.historyIndex;
				do {
					next += up ? -1 : 1;
				} while (entries[next]?.expression === this.expression);
				if (next < 0) return;
				this.historyIndex = next === entries.length ? -1 : next;
				this.expression = entries[next]?.expression ?? this.historyDraft;
				this.$nextTick(() => {
					const caret = up && input.value.includes('\n') ? 0 : input.value.length;
					input.setSelectionRange(caret, caret);
				});
				return;
			}
			if (event.key !== 'Enter') return;
			event.preventDefault();
			this.inspectType();
		},
		openDebugConsole(selection) {
			if (!this.enabled) return;
			if (selection.trim()) {
				this.historyIndex = -1;
				this.expression = selection;
			}
			this.panelOpen = true;
			this.showDebug();
		},
		showDebug() {
			this.debugOpen = true;
			this.$nextTick(() => this.$el.querySelector('.debug-prompt textarea')?.focus());
		},
		showTerminal() {
			this.debugOpen = false;
			this.$nextTick(() => this.ensureTerminal());
		},
		scrollDebug() {
			this.$nextTick(() => {
				const log = this.$el?.querySelector('.debug-log');
				if (log) log.scrollTop = log.scrollHeight;
			});
		},
		async inspectType() {
			const expression = this.expression.trim();
			if (!expression || !this.enabled || this.inspections.at(-1)?.pending) return;
			this.historyIndex = -1;
			const p = this.$parent;
			const path = p.searchEditorActive ? '' : p.selected?.path || '';
			const request = { path, expression, line: p.cursorLine || 1, column: p.cursorCol || 1 };
			if (this.inspections.length >= 50) this.inspections.shift();
			this.inspections.push({ ...request, pending: true });
			const item = this.inspections.at(-1);
			this.scrollDebug();
			try {
				if (!path.endsWith('.lean') || p.selected?.untitled || p.isExternalFile)
					throw new Error('Open a Lean file in this workspace first.');
				if (p.isDirty) throw new Error('Save the file before checking its type.');
				if (p.selected.staged || p.selectedDeleted)
					throw new Error('Open the working file to check its type.');
				const { data } = await axios.post('request/typeAt', request);
				if (!data?.normalized) throw new Error(data?.error || 'Lean returned no type.');
				item.normalized = data.normalized;
				if (this.expression.trim() === expression) this.expression = '';
			} catch (error) {
				item.error = error.response?.data?.error || error.message;
			} finally {
				item.pending = false;
				this.scrollDebug();
			}
		},
		/* Right-click in the terminal copies the current selection (repo
		   v-clipboard convention); with no selection it pastes the clipboard,
		   like a desktop terminal. Both replace the browser context menu. */
		onTermContextmenu(event) {
			event.preventDefault();
			event.stopPropagation();
			if (this.termSelectionText) {
				const clip = this.$refs.termClip && this.$refs.termClip.value;
				if (clip) clip.dispatchEvent(new MouseEvent('contextmenu', { cancelable: true, button: 2 }));
				return;
			}
			const term = this._xterm;
			if (!term || !navigator.clipboard) return;
			navigator.clipboard.readText().then((text) => {
				if (text && this._xterm === term) term.paste(text);
			}).catch(() => { /* clipboard unreadable without permission */ });
		},
		closePanel() { this.panelOpen = false; },
		togglePanel() { if (this.enabled) this.panelOpen = !this.panelOpen; },
		togglePanelMaximized() { this.panelMaximized = !this.panelMaximized; },
		/* Opening a file while maximized restores the editor area but keeps the
		   terminal open at its normal size (VSCode behaviour). */
		restorePanelForEditor() {
			if (!this.panelOpen || !this.panelMaximized) return;
			this.panelMaximized = false;
		},
		/* Ctrl/Cmd+click on a terminal diagnostic link (`path:line:col`): open it
		   in the parent's plain editor. */
		openTerminalFileAt({ path, line, col } = {}) {
			if (!path) return;
			const p = this.$parent;
			if (p?.isDirty && !confirm('You have unsaved changes. Discard them and switch files?')) return;
			this.restorePanelForEditor();
			// `diffCursor` is the existing line/col request consumed by loadDiff()
			// once the file text arrives; offsetAtLineCol clamps to line length.
			p?.openPlainTab?.(path, 0, { line: line || 1, col: col || 1 });
		},
		/* Ctrl/Cmd+click on a terminal folder link: focus it in the Explorer. */
		focusTerminalFolder({ path } = {}) {
			if (!path) return;
			const p = this.$parent;
			p?.setActivity?.('explorer');
			// Explorer is v-if, so the ref appears after the flush that mounts it.
			this.$nextTick(() => p?.$refs?.Explorer?.value?.revealPath?.(path));
		},
		startPanelResize(e) {
			const startY = e.clientY;
			let startH = this.panelHeight;
			if (this.panelMaximized) {
				const el = this.$el.querySelector('.panel');
				startH = el ? el.offsetHeight : this.panelHeight;
				this.panelMaximized = false;
				this.panelHeight = startH;
			}
			this.panelResizing = true;
			const onMove = (ev) => {
				const h = startH + (startY - ev.clientY);
				this.panelHeight = Math.max(60, Math.min(h, window.innerHeight - 120));
			};
			const onUp = () => {
				this.panelResizing = false;
				window.removeEventListener('mousemove', onMove);
				window.removeEventListener('mouseup', onUp);
			};
			window.addEventListener('mousemove', onMove);
			window.addEventListener('mouseup', onUp);
			e.preventDefault();
		},

		scheduleFit() {
			// A hidden browser tab reports a 0-size viewport. Sending that to the
			// PTY makes htop redraw onto a broken grid.
			if (document.hidden) return;
			if (this._fitT) clearTimeout(this._fitT);
			this._fitT = setTimeout(() => { this._fitT = null; this.fitTerminal(); }, 50);
		},

		/* Reconnect if needed and refit to the visible viewport. */
		onPageVisibility() {
			if (document.hidden) {
				if (this._fitT) { clearTimeout(this._fitT); this._fitT = null; }
				return;
			}
			const ws = this._ws;
			const down = !ws || ws.readyState === WebSocket.CLOSING || ws.readyState === WebSocket.CLOSED;
			if (down && this._xterm && !this._closing && !this._sessionEnded) {
				if (this._reconnectT) { clearTimeout(this._reconnectT); this._reconnectT = null; }
				this._connectPty(this._xterm);
			}
			if (this._terminalResumeFrame != null) return;
			this._terminalResumeFrame = requestAnimationFrame(() => {
				this._terminalResumeFrame = null;
				if (document.hidden) return;
				this.fitTerminal();
				const term = this._xterm;
				// A covered browser window can regain focus without a visibility change.
				if (!term) return;
				term.refresh(0, term.rows - 1);
				if (this._ptyCanRedraw && term.buffer.active.type === 'alternate' && this._ws?.readyState === WebSocket.OPEN) {
					// Full-screen apps can redraw static content the xterm buffer lost.
					try { this._ws.send(JSON.stringify({ type: 'redraw' })); } catch { /* socket closed */ }
				}
			});
		},

		/* Create the xterm.js terminal + PTY WebSocket if needed, then fit + focus. */
		ensureTerminal() {
			if (!this.enabled) return;
			if (this.debugOpen) return this.showDebug();
			const host = this.$el && this.$el.querySelector('.xterm-host');
			if (!host) return;
			if (!this._xterm) this.createTerminal(host);
			this.fitTerminal();
			this.focusTerminalInput();
		},
		createTerminal(host) {
			this.destroyTerminal();
			this._closing = false;
			this._sessionEnded = false;
			this._terminalOutputOffset = 0;
			if (!this._termSid) this._termSid = this.readTerminalSessionId();
			this.termConnecting = true;

			const term = new Terminal({
				cols: 80, rows: 24,
				convertEol: false,
				scrollback: 5000,
				// Right-click must keep the drag selection so it can copy it.
				rightClickSelectsWord: false,
				fontFamily: 'Menlo, Consolas, "Courier New", monospace',
				fontSize: 12.5,
				lineHeight: 1.15,
				theme: {
					background: '#181818', foreground: '#cccccc', cursor: '#cccccc',
					black: '#000000', red: '#cd3131', green: '#0dbc79', yellow: '#e5e510',
					blue: '#2472c8', magenta: '#bc3fbc', cyan: '#11a8cd', white: '#e5e5e5',
					brightBlack: '#666666', brightRed: '#f14c4c', brightGreen: '#23d18b',
					brightYellow: '#f5f543', brightBlue: '#3b8eea', brightMagenta: '#d670d6',
					brightCyan: '#29b8db', brightWhite: '#ffffff',
				},
			});
			const fit = new FitAddon();
			term.loadAddon(fit);
			term.open(host);
			this._xterm = term;
			this._fit = fit;
			term.onSelectionChange(() => {
				if (this._xterm !== term) return;
				this.termSelectionText = term.getSelection();
			});
			term.element.addEventListener('contextmenu', this.onTermContextmenu);
			this._setupTermDecorations(term);
			this._registerFileLinks(term);
			this._connectPty(term);
			term.onData((data) => {
				if (this._ws && this._ws.readyState === 1) this._ws.send(data);
				this._trackTermInput(data);
			});
		},
		/* The PTY session survives socket drops and panel/page remounts. */
		readTerminalSessionId() {
			const key = 'lean.terminal.sid';
			try {
				const existing = sessionStorage.getItem(key);
				if (/^[a-f0-9]{32}$/.test(existing || '')) return existing;
			} catch { /* storage can be unavailable */ }
			const bytes = new Uint8Array(16);
			(window.crypto || window.msCrypto).getRandomValues(bytes);
			const sid = Array.from(bytes, (b) => b.toString(16).padStart(2, '0')).join('');
			try { sessionStorage.setItem(key, sid); } catch { /* keep in memory */ }
			return sid;
		},
		_clearStoredTerminalSession() {
			try { sessionStorage.removeItem('lean.terminal.sid'); } catch { /* noop */ }
		},
		_connectPty(term) {
			const dims = (!this.debugOpen && this._fit?.proposeDimensions?.()) || { cols: term.cols, rows: term.rows };
			const base = document.baseURI || window.location.href;
			const url = new URL('api/terminal/ws', base);
			url.protocol = window.location.protocol === 'https:' ? 'wss:' : 'ws:';
			url.search = `?sid=${encodeURIComponent(this._termSid)}&cols=${dims.cols}&rows=${dims.rows}`;
			const ws = new WebSocket(url);
			ws.binaryType = 'arraybuffer';
			this._ws = ws;
			this._ptyCanRedraw = false;
			this.termConnecting = true;

			ws.onopen = () => {
				if (this._ws !== ws) return;
				this.termConnecting = false;
				this._reconnects = 0;
				this._ptyCols = 0;
				this._ptyRows = 0;
				try {
					const offset = this._terminalOutputOffset;
					ws.send(JSON.stringify({ type: 'attach', offset, replay: offset === 0 }));
				} catch { /* onclose will retry */ }
				this.fitTerminal();
			};
			let outputInterrupted = false;
			const writeOutput = (data, callback) => {
				try {
					term.write(data, callback);
					return true;
				} catch {
					// xterm rejects writes when its buffer fills. Keep the
					// offset at the first gap and resume on a fresh socket.
					outputInterrupted = true;
					ws.close();
					return false;
				}
			};
			ws.onmessage = (e) => {
				if (this._ws !== ws || outputInterrupted) return;
				const data = e.data;
				if (typeof data === 'string') {
					let control = null;
					try { control = JSON.parse(data); } catch { /* plain text */ }
					if (control?.type === 'ready') {
						this._ptyCanRedraw = control.redraw === true;
						return;
					}
					if (control?.type === 'resync' && Number.isSafeInteger(control.offset) && control.offset >= 0) {
						// Reset after any queued writes and before the replay is parsed.
						if (writeOutput('', () => term.reset())) this._terminalOutputOffset = control.offset;
						return;
					}
					if (control?.type === 'exit') {
						this._sessionEnded = true;
						term.write(`\r\n[terminal session ended: ${control.reason || 'pty exited'}]\r\n`);
						return;
					}
					writeOutput(data);
				} else {
					const bytes = new Uint8Array(data);
					if (!writeOutput(bytes)) return;
					this._terminalOutputOffset += bytes.byteLength;
				}
				this._schedulePromptScan();
			};
			ws.onerror = () => {
				if (this._ws === ws) this.termConnecting = false;
			};
			ws.onclose = () => {
				// A close from destroyTerminal(), or from a socket we already replaced.
				if (this._ws !== ws) return;
				this.termConnecting = false;
				this._ws = null;
				if (this._closing || this._xterm !== term || this._sessionEnded) return;
				const n = (this._reconnects || 0) + 1;
				this._reconnects = n;
				// Keep xterm's screen and resume the PTY stream at its last byte.
				this.termConnecting = true;
				const delay = Math.min(5000, 400 * n);
				this._reconnectT = setTimeout(() => {
					this._reconnectT = null;
					if (!this._closing && this.enabled && this._xterm === term && !this._ws) this._connectPty(term);
				}, delay);
			};
		},
		destroyTerminal(options = {}) {
			// Panel close only detaches. Explicit new-terminal kills the old PTY.
			if (options.killSession && this._termSid) {
				axios.post('api/terminal/new', { sid: this._termSid }).catch(() => { /* best effort */ });
				this._clearStoredTerminalSession();
				this._termSid = null;
			}
			this._closing = true;
			if (this._reconnectT) { clearTimeout(this._reconnectT); this._reconnectT = null; }
			this._clearTermDots();
			if (this._linkDisp) { try { this._linkDisp.dispose(); } catch { /* noop */ } this._linkDisp = null; }
			this._hideFileLinkTooltip();
			this._linkCache = null;
			this._dirCache = null;
			if (this._ws) { try { this._ws.close(1000, 'detach'); } catch { /* noop */ } this._ws = null; }
			if (this._xterm) {
				if (this._xterm.element) this._xterm.element.removeEventListener('contextmenu', this.onTermContextmenu);
				try { this._xterm.dispose(); } catch { /* noop */ }
				this._xterm = null;
			}
			this._fit = null;
			this.termConnecting = false;
		},
		/* Reflow xterm to the panel viewport. Called on open, panel resize,
		   maximize toggle, and window resize. */
		fitTerminal() {
			if (document.hidden || this.debugOpen) return;
			if (this._fit && this._xterm) {
				// A tab switch can report a collapsed viewport before
				// `document.hidden` flips. Reflowing xterm to that grid is what
				// scatters htop; keep the last real size instead.
				const dims = this._fit.proposeDimensions && this._fit.proposeDimensions();
				if (dims && this._ptyCols && this._ptyRows && (dims.cols < 20 || dims.rows < 6))
					return;
				try { this._fit.fit(); } catch { /* host not laid out yet */ }
				this._renderTermDots();
				this._sendPtySize();
			}
		},
		/* Tell the PTY when xterm's grid changes. */
		_sendPtySize() {
			if (this.debugOpen) return;
			const ws = this._ws;
			if (!ws || ws.readyState !== 1 || !this._fit || !this._fit.proposeDimensions) return;
			const dims = this._fit.proposeDimensions();
			if (!dims || !dims.cols || !dims.rows) return;
			const cols = Math.max(2, Math.min(300, dims.cols | 0));
			const rows = Math.max(2, Math.min(200, dims.rows | 0));
			if (this._ptyCols && this._ptyRows && (cols < 20 || rows < 6)) return;
			if (this._ptyCols === cols && this._ptyRows === rows) return;
			this._ptyCols = cols;
			this._ptyRows = rows;
			const buf = new Uint8Array(5);
			buf[0] = 1;
			buf[1] = (cols >> 8) & 0xff;
			buf[2] = cols & 0xff;
			buf[3] = (rows >> 8) & 0xff;
			buf[4] = rows & 0xff;
			try { ws.send(buf); } catch { /* socket gone */ }
		},
		/* "+" button → fresh shell; trash button → clear the screen. */
		newTerminal() {
			this.debugOpen = false;
			this.destroyTerminal({ killSession: true });
			this.$nextTick(() => this.ensureTerminal());
		},
		clearTerminal() {
			if (this._xterm) this._xterm.clear();
			else this.ensureTerminal();
		},
		focusTerminalInput() {
			if (this.enabled && this._xterm) this._xterm.focus();
		},

		/* ---- clickable file links (`path:line:col`) ---- */
		_registerFileLinks(term) {
			this._linkCache = new Map(); // repo path -> { exists, until } (10s TTL)
			this._dirCache = new Map();  // repo path -> { dir, until } (10s TTL)
			this._linkDisp = term.registerLinkProvider({
				provideLinks: (lineNumber, callback) => {
					this._provideFileLinks(lineNumber)
						.then((links) => callback(links))
						.catch(() => callback(undefined));
				},
			});
		},

		/* Shell cwd relative to the repo, read from the latest PS1 prompt. */
		_currentTermCwd() {
			const term = this._xterm;
			if (!term) return null;
			const promptY = this._findPromptY();
			if (promptY < 0) return null;
			const line = term.buffer.active.getLine(promptY);
			return line ? cwdFromPromptText(line.translateToString(true), this.repoRoot) : null;
		},

		/* Map a UTF-16 index in the trimmed line to a 0-based terminal cell. */
		_cellXForIndex(line, index, cols) {
			let utf16 = 0;
			const target = Math.max(0, Number(index) || 0);
			for (let x = 0; x < cols; x++) {
				const chars = line.getCell(x)?.getChars() || '';
				if (utf16 + chars.length > target) return x;
				utf16 += chars.length;
			}
			return Math.max(0, Math.min(cols - 1, target));
		},

		async _provideFileLinks(lineNumber) {
			const term = this._xterm;
			if (!term || term.buffer.active.type === 'alternate') return undefined;
			const line = term.buffer.active.getLine(lineNumber - 1);
			if (!line) return undefined;
			const text = line.translateToString(true);
			if (!text || (text.indexOf('/') < 0 && text.indexOf(':') < 0)) return undefined;

			const cwdRel = this._currentTermCwd();
			const found = [];
			// Private copy: xterm probes several lines concurrently and this
			// loop awaits path validation, so a shared /g regex would race.
			const re = new RegExp(FILE_LINK_RE);
			let m;
			while ((m = re.exec(text))) {
				const g = m.groups || {};
				const raw = g.path;
				const lead = g.lead || '';
				const startIdx = m.index + lead.length;
				const endIdx = m.index + m[0].length;
				if (!raw || endIdx <= startIdx) continue;
				// A bare word only counts when it looks like a path (has a
				// separator) or carries a diagnostic `:line` suffix.
				if (raw.indexOf('/') < 0 && g.line == null) continue;
				const startX = this._cellXForIndex(line, startIdx, term.cols) + 1;
				const endX = this._cellXForIndex(line, endIdx - 1, term.cols) + 1;
				const candidates = terminalPathCandidates(raw, cwdRel, this.repoRoot);
				if (!candidates.length) continue;
				const target = await this._resolveTerminalPath(candidates);
				// The panel may have been closed while the exists request ran.
				if (this._xterm !== term) return undefined;
				if (!target) continue;
				const rel = target.path;
				const isDir = target.dir;
				const lineNo = Math.max(1, parseInt(g.line, 10) || 1);
				const colNo = Math.max(1, parseInt(g.col, 10) || 1);
				const linkText = text.slice(startIdx, endIdx);
				found.push({
					range: {
						start: { x: startX, y: lineNumber },
						end: { x: Math.max(startX, endX), y: lineNumber },
					},
					text: linkText,
					decorations: { pointerCursor: true, underline: true },
					activate: (event) => {
						// Match VSCode: plain click keeps interacting with the
						// terminal; Ctrl/Cmd+click acts on the link.
						if (!event.ctrlKey && !event.metaKey) return;
						try { event.preventDefault(); } catch { /* noop */ }
						this._hideFileLinkTooltip();
						if (isDir) this.focusTerminalFolder({ path: rel });
						else this.openTerminalFileAt({ path: rel, line: lineNo, col: colNo });
					},
					hover: (event) => this._showFileLinkTooltip(event, isDir),
					leave: () => this._hideFileLinkTooltip(),
				});
			}
			return found.length ? found : undefined;
		},

		/* First candidate that exists, plus whether it is a folder. Results are
		   cached briefly like VSCode's link resolver so hovering every output
		   line doesn't spam the API. */
		async _resolveTerminalPath(candidates) {
			const cache = this._linkCache;
			if (!cache) return null;
			const now = Date.now();
			const toCheck = [];
			for (const p of candidates) {
				const hit = cache.get(p);
				if (!hit || hit.until <= now) toCheck.push(p);
			}
			if (toCheck.length) {
				try {
					const { data } = await axios.post('api/exists.json', { paths: toCheck });
					for (const p of toCheck) {
						cache.set(p, { exists: data?.exists?.[p] === true, until: now + 10000 });
					}
				} catch {
					return null;
				}
			}
			for (const p of candidates) {
				if (cache.get(p)?.exists) return { path: p, dir: await this._isTerminalDir(p) };
			}
			return null;
		},

		/* `api/explorer.json` succeeds only for directories (readdir fails with
		   ENOTDIR on files), so it doubles as a cheap file/folder probe. */
		async _isTerminalDir(rel) {
			const cache = this._dirCache;
			if (!cache) return false;
			const now = Date.now();
			const hit = cache.get(rel);
			if (hit && hit.until > now) return hit.dir;
			let dir = false;
			try {
				const { data } = await axios.get('api/explorer.json', { params: { dir: rel } });
				dir = !!(data && data.ok);
			} catch {
				dir = false;
			}
			cache.set(rel, { dir, until: now + 10000 });
			return dir;
		},

		_showFileLinkTooltip(event, isDir = false) {
			const term = this._xterm;
			if (!term || !term.element) return;
			const modifier = /Mac|iPhone|iPad/.test(navigator.platform) ? 'cmd' : 'ctrl';
			const label = isDir
				? `Focus folder in explorer (${modifier} + click)`
				: `Open file in editor (${modifier} + click)`;
			if (!this._linkTipEl) {
				const el = document.createElement('div');
				el.className = 'xterm-hover term-file-tip';
				// Created imperatively → no SFC scope attribute; inline styles.
				Object.assign(el.style, {
					position: 'fixed', zIndex: '1000', pointerEvents: 'none',
					padding: '4px 8px', borderRadius: '4px',
					background: '#252526', border: '1px solid #454545',
					color: '#cccccc', font: '12px/1.4 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif',
					boxShadow: '0 2px 8px rgba(0,0,0,0.45)', whiteSpace: 'nowrap',
				});
				term.element.appendChild(el);
				this._linkTipEl = el;
			}
			const el = this._linkTipEl;
			el.textContent = label;
			el.style.display = 'block';
			const rect = el.getBoundingClientRect();
			let left = (event.clientX || 0) + 14;
			let top = (event.clientY || 0) - rect.height - 10;
			if (left + rect.width > window.innerWidth - 8) left = (event.clientX || 0) - rect.width - 14;
			if (top < 8) top = (event.clientY || 0) + 18;
			el.style.left = `${Math.max(8, left)}px`;
			el.style.top = `${Math.max(8, top)}px`;
		},

		_hideFileLinkTooltip() {
			if (this._linkTipEl && this._linkTipEl.parentNode) {
				this._linkTipEl.parentNode.removeChild(this._linkTipEl);
			}
			this._linkTipEl = null;
		},

		/* ---- Terminal command decorations (left-gutter blue dot / current circle) ----
		   xterm.js draws its own grid, so VSCode-style command markers can't come from
		   DOM rows. Instead we overlay an absolutely-positioned gutter and place dots
		   with xterm markers (which track their line as the buffer scrolls). A prompt
		   line is detected by scanning buffer text for the bash PS1 pattern; the latest
		   prompt is the "current" (hollow circle) and a prompt that had a command
		   submitted flips to "executed" (blue dot). Hidden while an app holds the
		   alternate screen buffer (htop/vim/less). */
		_setupTermDecorations(term) {
			this._termGutterEl = this.$el && this.$el.querySelector('.term-gutter');
			if (this._termGutterEl) this._termGutterEl.innerHTML = '';
			this._termDots = [];
			this._currentDot = null;
			this._termTyped = false;
			this._termPendingExecute = false;
			this._termDisp = [];
			const push = (d) => { if (d && typeof d.dispose === 'function') this._termDisp.push(d); };
			push(term.onScroll(() => this._renderTermDots()));
			if (term.buffer && term.buffer.onBufferChange) {
				push(term.buffer.onBufferChange((b) => {
					this._renderTermDots();
					if (b && b.type === 'normal') this._schedulePromptScan();
				}));
			}
			this._schedulePromptScan();
		},
		_trackTermInput(data) {
			// Detect a submitted line (Enter) with printable input since the current
			// prompt → flag the current prompt to flip to "executed" on the next prompt.
			if (data.indexOf('\r') !== -1 || data.indexOf('\n') !== -1) {
				if (this._termTyped) this._termPendingExecute = true;
				this._termTyped = false;
				return;
			}
			if (data && Array.from(data).some((c) => { const x = c.charCodeAt(0); return x >= 0x20 && x <= 0x7e; })) {
				this._termTyped = true;
			}
		},
		_schedulePromptScan() {
			if (this._termScanT) clearTimeout(this._termScanT);
			this._termScanT = setTimeout(() => { this._termScanT = null; this._scanPrompts(); }, 110);
		},
		_termCellHeight() {
			const t = this._xterm;
			if (!t) return 0;
			const core = t._core;
			const d = core && core._renderService && core._renderService.dimensions;
			if (d && d.css && d.css.cell && d.css.cell.height) return d.css.cell.height;
			if (t.element && t.rows) return t.element.clientHeight / t.rows;
			return 18;
		},
		_findPromptY() {
			const t = this._xterm;
			if (!t) return -1;
			const buf = t.buffer.active;
			if (buf.type === 'alternate') return -1;
			// Absolute indices: a line's index is buf.baseY + its local y; the last
			// line in the buffer is buf.length - 1. Scan the recent tail bottom-up.
			const bottom = buf.length - 1;
			const top = Math.max(0, bottom - 400);
			// Match the interactive bash PS1: "user@host:path$ " (with optional command).
			const re = /^[\w.-]+@[\w.-]+:.*\$(\s|$)/;
			for (let y = bottom; y >= top; y--) {
				const line = buf.getLine(y);
				if (!line) continue;
				const txt = line.translateToString(true);
				if (txt && re.test(txt)) return y;
			}
			return -1;
		},
		_addTermDot(absY, type) {
			const t = this._xterm;
			if (!t) return null;
			const buf = t.buffer.active;
			// registerMarker(offset) anchors to absolute line (baseY + cursorY) + offset.
			const offset = absY - (buf.baseY + buf.cursorY);
			const marker = t.registerMarker(offset);
			if (!marker) return null;
			const el = document.createElement('div');
			el.className = 't-dot ' + type;
			// Dots are created imperatively, so they never receive the SFC
			// scope attribute — style them inline instead of via scoped CSS.
			this._styleTermDot(el, type);
			if (this._termGutterEl) this._termGutterEl.appendChild(el);
			const dot = { marker, type, el };
			this._termDots.push(dot);
			this._renderTermDots();
			return dot;
		},
		_styleTermDot(el, type) {
			el.style.position = 'absolute';
			el.style.left = '7px';
			el.style.width = '8px';
			el.style.height = '8px';
			el.style.borderRadius = '50%';
			el.style.boxSizing = 'border-box';
			if (type === 'executed') {
				el.style.background = '#3fc6ff';
				el.style.border = 'none';
			} else {
				el.style.background = 'transparent';
				el.style.border = '2px solid #cccccc';
			}
		},
		_setTermDotType(dot, type) {
			if (!dot || dot.type === type) return;
			dot.type = type;
			dot.el.className = 't-dot ' + type;
			this._styleTermDot(dot.el, type);
		},
		_removeTermDot(dot) {
			if (!dot) return;
			const idx = this._termDots.indexOf(dot);
			if (idx !== -1) this._termDots.splice(idx, 1);
			try { dot.marker.dispose(); } catch { /* noop */ }
			if (dot.el && dot.el.parentNode) dot.el.parentNode.removeChild(dot.el);
			if (this._currentDot === dot) this._currentDot = null;
		},
		_scanPrompts() {
			const t = this._xterm;
			if (!t) return;
			const py = this._findPromptY();
			if (py < 0) return;
			if (!this._currentDot) {
				this._currentDot = this._addTermDot(py, 'current');
				return;
			}
			const curLine = this._currentDot.marker.isDisposed ? -2 : this._currentDot.marker.line;
			if (curLine === py) return; // same prompt line, user still typing
			// A new prompt appeared on a different line.
			if (this._termPendingExecute) {
				this._setTermDotType(this._currentDot, 'executed');
				this._termPendingExecute = false;
			} else {
				// Moved without a submitted command (Ctrl+C / clear / redraw): drop the
				// stale marker rather than leave a stray circle above.
				this._removeTermDot(this._currentDot);
			}
			this._currentDot = this._addTermDot(py, 'current');
		},
		_renderTermDots() {
			const t = this._xterm;
			const gutter = this._termGutterEl;
			if (!t || !gutter) return;
			// Align the gutter overlay with the actual .xterm element (respects host padding).
			const xel = t.element;
			if (xel) { gutter.style.top = xel.offsetTop + 'px'; gutter.style.height = xel.clientHeight + 'px'; }
			const alt = t.buffer.active.type === 'alternate';
			const cellH = this._termCellHeight() || 18;
			const vpy = t.buffer.active.viewportY;
			const visibleH = t.rows * cellH;
			for (let i = this._termDots.length - 1; i >= 0; i--) {
				const dot = this._termDots[i];
				if (dot.marker.isDisposed || dot.marker.line < 0) {
					if (dot.el.parentNode) dot.el.parentNode.removeChild(dot.el);
					if (this._currentDot === dot) this._currentDot = null;
					this._termDots.splice(i, 1);
					continue;
				}
				if (alt) { dot.el.style.display = 'none'; continue; }
				const top = (dot.marker.line - vpy) * cellH + (cellH - 8) / 2;
				if (top < -8 || top > visibleH) { dot.el.style.display = 'none'; }
				else { dot.el.style.display = ''; dot.el.style.top = top + 'px'; }
			}
		},
		_clearTermDots() {
			if (this._termScanT) { clearTimeout(this._termScanT); this._termScanT = null; }
			if (this._termDisp) { for (const d of this._termDisp) { try { d.dispose(); } catch { /* noop */ } } }
			this._termDisp = [];
			for (const dot of this._termDots || []) {
				try { dot.marker.dispose(); } catch { /* noop */ }
				if (dot.el && dot.el.parentNode) dot.el.parentNode.removeChild(dot.el);
			}
			this._termDots = [];
			this._currentDot = null;
			this._termTyped = false;
			this._termPendingExecute = false;
			if (this._termGutterEl) this._termGutterEl.innerHTML = '';
		},
	},
});

const {
	$refs,
	enabled,
	termConnecting, termSelectionText, newTerminal, clearTerminal, focusTerminalInput, closePanel,
	panelOpen, panelHeight, panelResizing, panelMaximized,
	startPanelResize, togglePanelMaximized,
} = self.globals;
</script>

<style scoped>
/* Official VSCode codicon font (the @font-face lives in server/views/vscode.ejs). */
.codicon {
  font: normal normal normal 24px/1 codicon;
  display: inline-block;
  text-align: center;
  text-transform: none;
  text-rendering: auto;
  font-synthesis: none;
  -webkit-font-smoothing: antialiased;
}
.codicon-add::before { content: "\ea60"; }
.codicon-trash::before { content: "\ea81"; }
.codicon-close::before { content: "\ea76"; }
.codicon-screen-full::before { content: "\eb4c"; }
.codicon-screen-normal::before { content: "\eb4d"; }

.panel-host {
  display: flex;
  flex-direction: column;
  flex-shrink: 0;
  min-height: 0;
}
/* Maximized host fills the main area; the panel itself flexes inside it. */
.panel-host.maximized { flex: 1; min-height: 0; }
/* VSCode grid sash: 4px hit area between the editor and panel, transparent at
   rest and painted with the focusBorder color (#007FD4) on hover/drag. */
.panel-sash {
  flex-shrink: 0;
  height: 4px;
  box-sizing: border-box;
  position: relative;
  cursor: ns-resize;
  background: #181818;
  border-top: 1px solid #2b2b2b;
}
.panel-sash::before {
  content: "";
  position: absolute;
  left: 0;
  right: 0;
  top: 0;
  height: 100%;
  border-radius: 2px;
  background: transparent;
  transition: background-color .1s ease-out;
}
.panel-sash:hover::before,
.panel-sash.active::before { background: #007FD4; }
.panel {
  flex-shrink: 0;
  height: 220px;
  display: flex;
  flex-direction: column;
  background: #181818;
}
.panel.maximized { flex: 1; height: auto; min-height: 0; }
.panel-header {
  height: 30px;
  flex-shrink: 0;
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0 8px 0 12px;
  border-bottom: 1px solid #2b2b2b;
}
.panel-tabs { height: 100%; display: flex; gap: 16px; }
.debug-console { display: flex; flex-direction: column; flex: 1; min-height: 0; font: 14px/1.6 Consolas, monospace; }
.debug-log { flex: 1; overflow: auto; padding: 0 14px; }
.inspection { white-space: pre-wrap; overflow-wrap: anywhere; padding: 6px 0; border-bottom: 1px solid #333; }
.inspection small { color: #aaa; }
.debug-type { color: #4ec9b0; }
.debug-error { color: #f48771; }
.debug-prompt { display: flex; align-items: center; gap: 8px; padding: 5px 14px; border-top: 1px solid #444; color: #75beff; }
.debug-prompt textarea { flex: 1; min-width: 0; field-sizing: content; max-height: 6em; resize: none; background: transparent; color: #ddd; font: inherit; border: none; outline: none; }
.debug-prompt:focus-within { border-color: #007acc; }
.panel-tab {
  background: transparent;
  border: none;
  display: flex;
  align-items: center;
  padding: 0 2px;
  font-size: 11px;
  letter-spacing: 0.3px;
  color: #bbbbbb;
  border-bottom: 1px solid transparent;
  cursor: pointer;
}
.panel-tab.active { color: #e7e7e7; border-bottom-color: #007acc; }
.panel-actions { display: flex; align-items: center; gap: 4px; }
.panel-act {
  display: flex;
  align-items: center;
  justify-content: center;
  width: 22px;
  height: 22px;
  padding: 0;
  background: transparent;
  color: #cccccc;
  border: none;
  border-radius: 3px;
  cursor: pointer;
  font-size: 14px;
}
.panel-act:hover { background: rgba(255, 255, 255, 0.1); }
.panel-act .codicon { font-size: 16px; }
.panel-body {
  flex: 1;
  min-height: 0;
  overflow: auto;
  padding: 6px 12px 10px;
  font-family: Menlo, Consolas, "Courier New", monospace;
  font-size: 12.5px;
  line-height: 1.5;
  color: #cccccc;
}
/* xterm.js fills the panel body; it manages its own scrolling/viewport.
   Left padding reserves the command-decoration gutter (blue dot / circle). */
.xterm-host { position: relative; height: 100%; padding: 4px 6px 4px 22px; box-sizing: border-box; }
.term-connecting { padding: 8px 12px; color: #858585; }
/* Left-gutter command decorations: a BLUE filled dot marks an already-executed
   command; a hollow circle marks the current prompt line. */
.term-gutter { position: absolute; left: 0; pointer-events: none; z-index: 5; }
/* Invisible copy trigger for the terminal right-click selection. */
.term-clip { display: none; }
</style>
