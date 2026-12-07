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
 * Resize caveat: with `script` we hold the PTY only through pipes (no master
 * fd), so we cannot issue TIOCSWINSZ after launch. The initial size is taken
 * from the `cols`/`rows` query params (the frontend reports its viewport); a
 * later panel resize refits xterm's viewport but the PTY grid keeps its launch
 * dimensions. Re-running the program picks up the new size.
 */
import { spawn } from 'node:child_process';
import { REPO_ROOT } from './lean/modulePath.js';

const SHELL = process.env.SHELL || '/bin/bash';
/** Server-originated WebSocket ping. The browser cannot send ping frames. */
const PING_INTERVAL_MS = 20_000;
/** No `pong` within this window means the channel is half-open. */
const PONG_DEADLINE_MS = 10_000;

function clampInt(v, lo, hi, fallback) {
  const n = parseInt(v, 10);
  if (!Number.isFinite(n) || Number.isNaN(n)) return fallback;
  return Math.max(lo, Math.min(hi, n));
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
  let pingTimer = null;
  let pongTimer = null;
  let awaitingPong = false;
  const send = (chunk) => {
    try { if (ws.readyState === 1 /* ws.OPEN */) ws.send(chunk); } catch { /* socket gone */ }
  };
  const stopKeepalive = () => {
    if (pingTimer) clearInterval(pingTimer);
    if (pongTimer) clearTimeout(pongTimer);
    pingTimer = null;
    pongTimer = null;
    awaitingPong = false;
  };
  const teardown = () => {
    if (dead) return;
    dead = true;
    stopKeepalive();
    try { child.stdin.end(); } catch { /* noop */ }
    try { child.kill('SIGHUP'); } catch { /* noop */ }
    setTimeout(() => { try { child.kill('SIGKILL'); } catch { /* noop */ } }, 1500);
    try { ws.close(); } catch { /* noop */ }
  };
  // Ping frames stay on the WebSocket. They are not `message` events, so they
  // never reach the PTY stdin (that would be a keystroke).
  const dropSilentSocket = () => {
    stopKeepalive();
    try { ws.terminate(); } catch { /* already gone */ }
    teardown();
  };
  ws.on('pong', () => {
    awaitingPong = false;
    if (pongTimer) clearTimeout(pongTimer);
    pongTimer = null;
  });
  pingTimer = setInterval(() => {
    if (dead) return;
    if (ws.readyState !== 1 || awaitingPong) { dropSilentSocket(); return; }
    awaitingPong = true;
    try { ws.ping(); } catch { dropSilentSocket(); return; }
    pongTimer = setTimeout(() => {
      if (!dead && awaitingPong) dropSilentSocket();
    }, PONG_DEADLINE_MS);
  }, PING_INTERVAL_MS);

  child.stdout.on('data', send);
  child.stderr.on('data', send); // script's own output (none with -q) + any stray writes
  child.on('error', (e) => send(Buffer.from(`\r\n[terminal error: ${String(e?.message || e)}]\r\n`)));
  child.on('close', () => { send(Buffer.from('\r\n')); teardown(); });

  ws.on('message', (msg) => {
    if (dead) return;
    try { child.stdin.write(msg); } catch { /* noop */ }
  });
  ws.on('close', teardown);
  ws.on('error', teardown);
}
