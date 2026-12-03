<template>
	<div class="panel" :class="{ maximized: maximized }" :style="maximized ? null : { height: height + 'px' }">
		<div class="panel-header">
			<div class="panel-tabs">
				<div class="panel-tab active" title="Terminal (Ctrl+`)">Terminal</div>
			</div>
			<div class="panel-actions">
				<button class="panel-act" title="New Terminal (Ctrl+Shift+`)" @click="newTerminal"><span class="codicon codicon-add" aria-hidden="true"></span></button>
				<button class="panel-act" title="Kill Terminal" @click="clearTerminal"><span class="codicon codicon-trash" aria-hidden="true"></span></button>
				<button class="panel-act" :title="maximized ? 'Restore Panel Size' : 'Maximize Panel Size'" @click="toggleMaximize"><span class="codicon" :class="maximized ? 'codicon-screen-normal' : 'codicon-screen-full'" aria-hidden="true"></span></button>
				<button class="panel-act" title="Close Panel (Ctrl+J)" @click="closePanel"><span class="codicon codicon-close" aria-hidden="true"></span></button>
			</div>
		</div>
		<div class="panel-body" @click="focusTerminalInput">
			<div v-if="enabled" class="xterm-host"><div class="term-gutter"></div></div>
			<div v-else-if="availabilityLoaded" class="terminal-locked" @click.stop>
				<span class="terminal-lock-icon" aria-hidden="true">
					<svg viewBox="0 0 24 24" width="28" height="28" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
						<rect x="5" y="10" width="14" height="10" rx="2"></rect>
						<path d="M8 10V7a4 4 0 0 1 8 0v3"></path>
					</svg>
				</span>
				<div class="terminal-locked-title">Terminal disabled</div>
				<div class="terminal-locked-hint">The integrated terminal is disabled by server configuration.</div>
			</div>
			<div v-if="termConnecting" class="term-connecting">Connecting terminal…</div>
		</div>
	</div>
</template>

<script setup>
import Vue from "../js/vue.js";
import axios from 'axios';
import { Terminal } from '@xterm/xterm';
import { FitAddon } from 'xterm-addon-fit';
import '@xterm/xterm/css/xterm.css';

const props = defineProps({
	height: Number,
	maximized: Boolean,
});
const emit = defineEmits(['close', 'toggle-maximize']);

const self = new Vue({
	props,

	data() {
		return {
			enabled: false,
			availabilityLoaded: false,
			termConnecting: false,
			// Real PTY terminal (xterm.js). Instances live on non-reactive
			// instance props: this._xterm, this._fit, this._ws.
		};
	},

	/* The panel height/maximize state lives in the parent (persisted); refit
	   whenever either changes, debounced so dragging the sash stays smooth. */
	$watch: {
		height() { this.scheduleFit(); },
		maximized() { this.scheduleFit(); },
	},

	async mounted() {
		this._onWindowResize = () => this.scheduleFit();
		window.addEventListener('resize', this._onWindowResize);
		try {
			const { data } = await axios.get('api/terminal/info.json');
			this.enabled = data?.enabled === true;
		} catch {
			this.enabled = false;
		} finally {
			this.availabilityLoaded = true;
			if (this.enabled) this.$nextTick(() => this.ensureTerminal());
		}
	},

	unmounted() {
		window.removeEventListener('resize', this._onWindowResize);
		if (this._fitT) { clearTimeout(this._fitT); this._fitT = null; }
		this.destroyTerminal();
	},

	methods: {
		closePanel() { emit('close'); },
		toggleMaximize() { emit('toggle-maximize'); },

		scheduleFit() {
			if (this._fitT) clearTimeout(this._fitT);
			this._fitT = setTimeout(() => { this._fitT = null; this.fitTerminal(); }, 50);
		},

		/* Create the xterm.js terminal + PTY WebSocket if needed, then fit + focus. */
		ensureTerminal() {
			if (!this.enabled) return;
			const host = this.$el && this.$el.querySelector('.xterm-host');
			if (!host) return;
			if (!this._xterm) this.createTerminal(host);
			this.fitTerminal();
			this.focusTerminalInput();
		},
		createTerminal(host) {
			this.destroyTerminal();
			this.termConnecting = true;

			const term = new Terminal({
				cols: 80, rows: 24,
				convertEol: false,
				scrollback: 5000,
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
			this._setupTermDecorations(term);

			// Report the viewport size so the PTY launches at the right dimensions
			// (sets COLUMNS/LINES; ncurses apps like htop draw to that grid).
			const dims = (fit.proposeDimensions && fit.proposeDimensions()) || { cols: 80, rows: 24 };
			const base = document.baseURI || window.location.href;
			const url = new URL('api/terminal/ws', base);
			url.protocol = window.location.protocol === 'https:' ? 'wss:' : 'ws:';
			url.search = `?cols=${dims.cols}&rows=${dims.rows}`;
			const ws = new WebSocket(url);
			ws.binaryType = 'arraybuffer';
			this._ws = ws;

			ws.onopen = () => { this.termConnecting = false; this.fitTerminal(); };
			ws.onmessage = (e) => {
				const data = e.data;
				if (typeof data === 'string') term.write(data);
				else term.write(new Uint8Array(data));
				this._schedulePromptScan();
			};
			ws.onerror = () => {
				this.termConnecting = false;
				term.write('\r\n[terminal connection error — reload the page]\r\n');
			};
			ws.onclose = () => {
				this.termConnecting = false;
				if (this._ws === ws) this._ws = null;
			};
			term.onData((data) => {
				if (this._ws && this._ws.readyState === 1) this._ws.send(data);
				this._trackTermInput(data);
			});
		},
		destroyTerminal() {
			this._clearTermDots();
			if (this._ws) { try { this._ws.close(); } catch { /* noop */ } this._ws = null; }
			if (this._xterm) { try { this._xterm.dispose(); } catch { /* noop */ } this._xterm = null; }
			this._fit = null;
			this.termConnecting = false;
		},
		/* Reflow xterm to the panel viewport. Called on open, panel resize,
		   maximize toggle, and window resize. */
		fitTerminal() {
			if (this._fit && this._xterm) {
				try { this._fit.fit(); } catch { /* host not laid out yet */ }
				this._renderTermDots();
			}
		},
		/* "+" button → fresh shell; trash button → clear the screen. */
		newTerminal() {
			this.destroyTerminal();
			this.$nextTick(() => this.ensureTerminal());
		},
		clearTerminal() {
			if (this._xterm) this._xterm.clear();
			else this.ensureTerminal();
		},
		focusTerminalInput() {
			if (this.enabled && this._xterm) this._xterm.focus();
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
	enabled, availabilityLoaded,
	termConnecting, newTerminal, clearTerminal, focusTerminalInput, closePanel, toggleMaximize,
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
.panel-tabs { height: 100%; display: flex; }
.panel-tab {
  display: flex;
  align-items: center;
  padding: 0 2px;
  font-size: 11px;
  letter-spacing: 0.3px;
  color: #bbbbbb;
  border-bottom: 1px solid transparent;
  cursor: default;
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
.terminal-locked {
  height: 100%;
  min-height: 90px;
  display: flex;
  flex-direction: column;
  align-items: center;
  justify-content: center;
  gap: 7px;
  text-align: center;
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
  color: #969696;
  padding: 14px;
  box-sizing: border-box;
}
.terminal-lock-icon { color: #858585; display: inline-flex; margin-bottom: 2px; }
.terminal-locked-title { color: #d4d4d4; font-size: 13px; font-weight: 600; }
.terminal-locked-hint { max-width: 520px; font-size: 12px; line-height: 1.45; }
.terminal-locked-hint code { color: #ce9178; }
/* Left-gutter command decorations: a BLUE filled dot marks an already-executed
   command; a hollow circle marks the current prompt line. */
.term-gutter { position: absolute; left: 0; pointer-events: none; z-index: 5; }
</style>
