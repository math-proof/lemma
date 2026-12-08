/**
 * Real PTY backend for the integrated terminal (bottom panel, Ctrl+J / Ctrl+`).
 *
 * The sandbox has no C++ toolchain, so the native `node-pty` addon cannot be
 * built here. Instead we allocate a pseudo-terminal with util-linux `script`:
 * `script -qefc '<cmd>'` runs the command inside a fresh PTY, which makes
 * ncurses/full-screen apps (htop, top, vim, less, man, ...) behave exactly as
 * they do in a real terminal — they see isatty()=true, switch the alternate
 * screen buffer, position the cursor, and repaint live.
 *
 * Transport: stdout/stderr from the PTY is streamed to the WebSocket as binary;
 * inbound messages (keystrokes emitted by xterm.js) are written to the PTY's
 * stdin. One WS connection == one persistent interactive shell; closing the
 * socket tears the shell down.
 *
 * Resize: xterm reports the viewport as a 5-byte binary frame
 * `[1, cols_hi, cols_lo, rows_hi, rows_lo]`. `stty` applies that size to the
 * PTY slave, and the kernel signals the foreground program (htop) so it
 * clears and redraws on the new grid. A text frame is keystrokes and is
 * written to the shell.
 */
import { spawn } from 'node:child_process';
import { readFileSync, readlinkSync } from 'node:fs';
import { REPO_ROOT } from './lean/modulePath.js';

const SHELL = process.env.SHELL || '/bin/bash';

function clampInt(v, lo, hi, fallback) {
  const n = parseInt(v, 10);
  if (!Number.isFinite(n) || Number.isNaN(n)) return fallback;
  return Math.max(lo, Math.min(hi, n));
}

/** Slave device of the shell `script` started, e.g. `/dev/pts/3`. */
function slavePts(scriptPid) {
  let text = '';
  try { text = readFileSync(`/proc/${scriptPid}/task/${scriptPid}/children`, 'utf8'); }
  catch { return null; }
  for (const pid of text.trim().split(/\s+/)) {
    if (!pid) continue;
    try {
      const dest = readlinkSync(`/proc/${pid}/fd/0`);
      if (/^\/dev\/pts\/\d+$/.test(dest)) return dest;
    } catch { /* child exited between the read and the lookup */ }
  }
  return null;
}

export function attachTerminalPty(ws, req) {
  let url;
  try { url = new URL(req.url, 'http://localhost'); } catch { url = new URL('http://localhost/'); }
  const cols = clampInt(url.searchParams.get('cols'), 2, 300, 80);
  const rows = clampInt(url.searchParams.get('rows'), 2, 200, 24);

  const env = {
    ...process.env,
    TERM: 'xterm-256color',
    COLORTERM: 'truecolor',
    COLUMNS: String(cols),
    LINES: String(rows),
    GIT_PAGER: 'cat',
    LANG: process.env.LANG || 'C.UTF-8',
    LC_ALL: process.env.LC_ALL || 'C.UTF-8',
  };

  // -q quiet (no "Script started/done" chatter), -e return the child exit code,
  // -f flush after every write, -c command. `exec` replaces the wrapper shell
  // with an interactive *login* shell so ~/.bashrc (colored PS1) is loaded and
  // the prompt looks like a real VSCode terminal.
  const child = spawn('script', ['-qefc', `exec ${SHELL} -il`, '/dev/null'], {
    cwd: REPO_ROOT,
    env,
    stdio: ['pipe', 'pipe', 'pipe'],
  });

  let dead = false;
  // PTY reads are slices of Node's buffer pool. `ws` sends that slice as the
  // frame body without copying it, and the next read can overwrite the pool
  // before the socket drains. A full-screen repaint (htop) does that, the
  // browser sees a broken frame, and it closes the socket. Copy, then merge
  // one animation frame into a single message.
  let pending = [];
  let flushTimer = null;
  const flush = () => {
    flushTimer = null;
    if (dead || pending.length === 0) return;
    if (ws.readyState !== 1) {
      if (ws.readyState === 0) flushTimer = setTimeout(flush, 16);
      else pending = [];
      return;
    }
    // A backed-up socket means the browser (or the Windows relay in front of
    // it) is not taking htop's redraw. Hold the bytes and stop reading the
    // PTY until the buffer drains, instead of pushing a burst that the relay
    // answers by closing the browser socket.
    if (ws.bufferedAmount > 256 * 1024) {
      try { child.stdout.pause(); child.stderr.pause(); } catch { /* noop */ }
      flushTimer = setTimeout(flush, 16);
      return;
    }
    const chunk = pending.length === 1 ? pending[0] : Buffer.concat(pending);
    pending = [];
    try { ws.send(chunk); } catch { /* close handler tears the shell down */ }
    if (ws.bufferedAmount < 64 * 1024) {
      try { child.stdout.resume(); child.stderr.resume(); } catch { /* noop */ }
    }
  };
  const enqueue = (chunk) => {
    if (dead || !chunk || chunk.length === 0) return;
    pending.push(Buffer.from(chunk));
    if (!flushTimer) flushTimer = setTimeout(flush, 16);
  };
  const teardown = (why) => {
    if (dead) return;
    dead = true;
    if (waitTimer) clearTimeout(waitTimer);
    if (flushTimer) clearTimeout(flushTimer);
    flushTimer = null;
    if (pending.length && ws.readyState === 1) {
      const chunk = pending.length === 1 ? pending[0] : Buffer.concat(pending);
      try { ws.send(chunk); } catch { /* socket gone */ }
    }
    pending = [];
    if (why && why !== 'ws-close') console.error('[terminal]', why);
    try { child.stdin.end(); } catch { /* noop */ }
    try { child.kill('SIGHUP'); } catch { /* noop */ }
    setTimeout(() => { try { child.kill('SIGKILL'); } catch { /* noop */ } }, 1500);
    try { ws.close(); } catch { /* noop */ }
  };
  // No WebSocket ping frames. The browser cannot send them, and Windows
  // localhost forwarding does not return the pong; a ping on that path is
  // what closed a live htop. The shell lasts until this connection closes.
  // TCP keepalive reaps a vanished peer without a frame the browser can see.
  try { ws._socket?.setKeepAlive(true, 60_000); } catch { /* noop */ }
  try { ws._socket?.setTimeout(0); } catch { /* noop */ }
  // Leave Nagle enabled. Disabling it turned htop's redraw into a storm of
  // tiny packets, and the Windows localhost relay closes the browser socket.

  child.stdout.on('data', enqueue);
  child.stderr.on('data', enqueue); // script's own output (none with -q) + any stray writes
  child.on('error', (e) => enqueue(Buffer.from(`\r\n[terminal error: ${String(e?.message || e)}]\r\n`)));
  child.on('close', (code, signal) => {
    enqueue(Buffer.from('\r\n'));
    teardown(`pty exit ${code ?? ''} ${signal || ''}`.trim());
  });

  let ptyPath = null;
  let applied = null;
  let queued = null;
  let resizing = false;
  let waits = 0;
  let waitTimer = null;
  const pumpResize = () => {
    if (dead || resizing || !queued) return;
    const next = queued;
    if (applied && applied.cols === next.cols && applied.rows === next.rows) {
      queued = null;
      return;
    }
    if (!ptyPath) ptyPath = slavePts(child.pid);
    if (!ptyPath) {
      // `script` may not have forked the shell yet. Keep the requested size.
      if (waits < 40 && !waitTimer) {
        waits += 1;
        waitTimer = setTimeout(() => { waitTimer = null; pumpResize(); }, 50);
      }
      return;
    }
    queued = null;
    resizing = true;
    const proc = spawn('stty', ['-F', ptyPath, 'rows', String(next.rows), 'cols', String(next.cols)], {
      stdio: 'ignore',
    });
    const done = (code) => {
      resizing = false;
      if (code === 0) applied = next;
      else ptyPath = null;
      if (!dead) pumpResize();
    };
    proc.on('exit', done);
    proc.on('error', () => done(1));
  };
  const resizePty = (cols, rows) => {
    queued = { cols: clampInt(cols, 2, 300, 80), rows: clampInt(rows, 2, 200, 24) };
    pumpResize();
  };

  ws.on('message', (msg) => {
    if (dead) return;
    // Binary 5-byte frame: viewport size. Never write it to the shell.
    if (Buffer.isBuffer(msg) && msg.length === 5 && msg[0] === 1) {
      resizePty(msg.readUInt16BE(1), msg.readUInt16BE(3));
      return;
    }
    try { child.stdin.write(msg); } catch { /* noop */ }
  });
  ws.on('close', (code) => teardown(code === 1000 || code === 1001 ? 'ws-close' : `ws close ${code}`));
  ws.on('error', (e) => teardown(`ws error ${String(e?.message || e)}`));
}
