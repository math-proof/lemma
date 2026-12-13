/**
 * Detached PTY sessions for the integrated terminal.
 *
 * A WebSocket is only a view onto a session. The shell lives in a separate
 * helper process listening on a user-only Unix socket, so a dropped browser
 * socket or a PM2 worker restart does not send SIGHUP to htop. Each helper
 * keeps a bounded output ring and replays it when a view reconnects.
 *
 * Socket frames (both directions):
 *   byte 0: type, bytes 1..4: big-endian payload length, then payload.
 * Types: 1 output, 2 input, 3 resize JSON, 4 exit JSON, 5 kill.
 */
import { spawn } from 'node:child_process';
import crypto from 'node:crypto';
import {
  chmodSync,
  existsSync,
  mkdirSync,
  readFileSync,
  readlinkSync,
  unlinkSync,
} from 'node:fs';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { REPO_ROOT } from './lean/modulePath.js';

const WORKER_FILE = fileURLToPath(import.meta.url);
const SESSION_DIR = path.join(os.tmpdir(), 'lean-terminal-sessions');
const SID_RE = /^[a-f0-9]{32}$/;
const MAX_FRAME = 8 * 1024 * 1024;
const RING_LIMIT = 512 * 1024;
const IDLE_TTL_MS = 2 * 60 * 60 * 1000;

export const TERMINAL_FRAME = {
  OUTPUT: 1,
  INPUT: 2,
  RESIZE: 3,
  EXIT: 4,
  KILL: 5,
  ATTACH: 6,
  RESYNC: 7,
};

export function newTerminalSessionId() {
  return crypto.randomBytes(16).toString('hex');
}

export function validTerminalSessionId(sid) {
  return SID_RE.test(String(sid || ''));
}

function socketPath(sid) {
  return path.join(SESSION_DIR, `${sid}.sock`);
}

function ensureSessionDir() {
  mkdirSync(SESSION_DIR, { recursive: true, mode: 0o700 });
  try { chmodSync(SESSION_DIR, 0o700); } catch { /* best effort */ }
}

export function encodeTerminalFrame(type, payload = Buffer.alloc(0)) {
  const body = Buffer.isBuffer(payload) ? payload : Buffer.from(String(payload));
  const header = Buffer.alloc(5);
  header[0] = type;
  header.writeUInt32BE(body.length, 1);
  return Buffer.concat([header, body]);
}

/** Incremental parser for the length-prefixed Unix-socket protocol. */
export function createTerminalFrameParser(onFrame) {
  let buffer = Buffer.alloc(0);
  return (chunk) => {
    buffer = buffer.length ? Buffer.concat([buffer, chunk]) : Buffer.from(chunk);
    while (buffer.length >= 5) {
      const type = buffer[0];
      const length = buffer.readUInt32BE(1);
      if (length > MAX_FRAME) throw new Error(`terminal frame too large: ${length}`);
      if (buffer.length < 5 + length) return;
      const payload = buffer.subarray(5, 5 + length);
      buffer = buffer.subarray(5 + length);
      onFrame(type, payload);
    }
  };
}

function connectOnce(sid) {
  return new Promise((resolve, reject) => {
    const socket = net.createConnection(socketPath(sid));
    const timer = setTimeout(() => {
      socket.destroy();
      reject(new Error('terminal session connect timeout'));
    }, 1500);
    socket.once('connect', () => {
      clearTimeout(timer);
      resolve(socket);
    });
    socket.once('error', (error) => {
      clearTimeout(timer);
      socket.destroy();
      reject(error);
    });
  });
}

function spawnSession(sid, cols, rows) {
  ensureSessionDir();
  // Double fork: this short-lived launcher starts the session leader and
  // exits immediately. The helper is then reparented to init before a later
  // PM2 reload enumerates the server's descendants. `detached` also gives it
  // its own process group, so terminal signals stay isolated.
  const launcher = spawn(process.execPath, [WORKER_FILE, '--launch', sid, String(cols), String(rows)], {
    cwd: REPO_ROOT,
    stdio: 'ignore',
  });
  launcher.unref();
}

/** Connect to an existing helper, starting it if this is the first view. */
export async function connectTerminalSession(sid, cols = 80, rows = 24) {
  if (!validTerminalSessionId(sid)) throw new Error('invalid terminal session id');
  ensureSessionDir();
  try {
    return await connectOnce(sid);
  } catch (firstError) {
    // A stale socket from a crashed helper is safe to remove; a live helper
    // may still be starting, so retry before spawning a duplicate.
    if (firstError?.code !== 'ENOENT' && firstError?.code !== 'ECONNREFUSED') throw firstError;
    try { unlinkSync(socketPath(sid)); } catch { /* absent or in use */ }
    spawnSession(sid, cols, rows);
    let lastError = firstError;
    for (let i = 0; i < 60; i++) {
      await new Promise((resolve) => setTimeout(resolve, 50));
      try { return await connectOnce(sid); } catch (error) { lastError = error; }
    }
    throw lastError;
  }
}

/** Best-effort kill for the "new terminal" button; never starts a helper. */
export function killTerminalSession(sid) {
  if (!validTerminalSessionId(sid)) return Promise.resolve(false);
  return new Promise((resolve) => {
    if (!existsSync(socketPath(sid))) { resolve(false); return; }
    const socket = net.createConnection(socketPath(sid));
    const timer = setTimeout(() => { socket.destroy(); resolve(false); }, 1000);
    socket.once('connect', () => {
      clearTimeout(timer);
      try { socket.write(encodeTerminalFrame(TERMINAL_FRAME.KILL)); } catch { /* noop */ }
      setTimeout(() => { socket.destroy(); resolve(true); }, 50);
    });
    socket.once('error', () => { clearTimeout(timer); socket.destroy(); resolve(false); });
  });
}

/* ---- helper process ---------------------------------------------------- */

function slavePts(scriptPid) {
  let text = '';
  try { text = readFileSync(`/proc/${scriptPid}/task/${scriptPid}/children`, 'utf8'); }
  catch { return null; }
  for (const pid of text.trim().split(/\s+/)) {
    if (!pid) continue;
    try {
      const dest = readlinkSync(`/proc/${pid}/fd/0`);
      if (/^\/dev\/pts\/\d+$/.test(dest)) return dest;
    } catch { /* child exited */ }
  }
  return null;
}

function runWorker(sid, cols, rows) {
  ensureSessionDir();
  const sock = socketPath(sid);
  // Do not unlink an existing path here: another worker may already own a
  // live session. Stale paths are removed by the connector only after
  // ECONNREFUSED; a bind loser exits without touching the winner's socket.

  const env = {
    ...process.env,
    TERM: 'xterm-256color',
    COLORTERM: 'truecolor',
    GIT_PAGER: 'cat',
    LANG: process.env.LANG || 'C.UTF-8',
    LC_ALL: process.env.LC_ALL || 'C.UTF-8',
  };
  // ncurses treats exported dimensions as overrides and can ignore the PTY
  // window size even after SIGWINCH. Only the PTY should supply these values.
  delete env.COLUMNS;
  delete env.LINES;
  const shell = process.env.SHELL || '/bin/bash';
  const child = spawn('script', ['-qefc', `exec ${shell} -il`, '/dev/null'], {
    cwd: REPO_ROOT,
    env,
    stdio: ['pipe', 'pipe', 'pipe'],
  });

  const clients = new Set();
  const attached = new Set();
  let outputOffset = 0;
  let ring = Buffer.alloc(0);
  let dead = false;
  let ptyPath = null;
  /** Last size a successful `stty` applied to the PTY. */
  let lastApplied = null;
  let sttyBusy = false;
  let ptyWaitTimer = null;
  /** Coalesced different-size request; applied only after any in-flight redraw pair. */
  let queuedResize = null;
  let recoveryRedraw = false;
  /**
   * Same-size redraw: `stty` nudge, wait for exit, then `stty` the real size.
   * `final` stays until that second call is spawned — a later resize cannot drop it.
   * @type {null | { nudge: { cols: number, rows: number }, final: { cols: number, rows: number }, phase: 'nudge' | 'final' }}
   */
  let redraw = null;
  let idleTimer = null;

  const resetIdle = () => {
    if (idleTimer) clearTimeout(idleTimer);
    // An attached view keeps the session alive even when htop is quiet.
    if (clients.size > 0) return;
    idleTimer = setTimeout(() => shutdown('idle'), IDLE_TTL_MS);
  };

  const broadcast = (type, payload) => {
    const frame = encodeTerminalFrame(type, payload);
    for (const socket of clients) {
      if (socket.destroyed) { clients.delete(socket); continue; }
      if (type === TERMINAL_FRAME.OUTPUT && !attached.has(socket)) continue;
      try { socket.write(frame); } catch { clients.delete(socket); }
    }
  };

  const remember = (chunk) => {
    ring = ring.length ? Buffer.concat([ring, chunk]) : Buffer.from(chunk);
    if (ring.length > RING_LIMIT) ring = ring.subarray(ring.length - RING_LIMIT);
  };

  const appendOutput = (chunk) => {
    if (dead || !chunk?.length) return;
    const data = Buffer.from(chunk);
    outputOffset += data.length;
    remember(data);
    broadcast(TERMINAL_FRAME.OUTPUT, data);
  };

  const sameSize = (a, b) => !!a && !!b && a.cols === b.cols && a.rows === b.rows;

  /** Off-by-one size so the kernel delivers SIGWINCH before the real restore. */
  const nudgeSize = (size) => {
    if (size.rows > 2) return { cols: size.cols, rows: size.rows - 1 };
    if (size.cols > 2) return { cols: size.cols - 1, rows: size.rows };
    return { cols: size.cols, rows: size.rows + 1 };
  };

  const pumpStty = () => {
    ptyWaitTimer = null;
    if (dead || sttyBusy) return;
    if (!ptyPath) ptyPath = slavePts(child.pid);
    if (!ptyPath) {
      ptyWaitTimer = setTimeout(pumpStty, 50);
      return;
    }
    let next = null;
    if (redraw) {
      next = redraw.phase === 'nudge' ? redraw.nudge : redraw.final;
    } else if (queuedResize) {
      next = queuedResize;
      queuedResize = null;
      if (sameSize(next, lastApplied) && next.allowNudge === false) return pumpStty();
      if (sameSize(next, lastApplied)) {
        redraw = { nudge: nudgeSize(next), final: next, phase: 'nudge' };
        next = redraw.nudge;
      }
    } else if (recoveryRedraw && lastApplied) {
      recoveryRedraw = false;
      redraw = { nudge: nudgeSize(lastApplied), final: lastApplied, phase: 'nudge' };
      next = redraw.nudge;
    } else {
      return;
    }
    const redrawPhase = redraw ? redraw.phase : null;
    sttyBusy = true;
    const proc = spawn('stty', ['-F', ptyPath, 'rows', String(next.rows), 'cols', String(next.cols)], {
      stdio: 'ignore',
    });
    const done = (code) => {
      sttyBusy = false;
      if (code === 0) lastApplied = { cols: next.cols, rows: next.rows };
      else ptyPath = null;
      // Advance the pair only when this exit was for that pair's current step.
      if (redrawPhase === 'nudge' && redraw) redraw.phase = 'final';
      else if (redrawPhase === 'final') redraw = null;
      if (!dead) pumpStty();
    };
    proc.on('exit', done);
    proc.on('error', () => done(1));
  };

  const resize = (nextCols, nextRows, allowNudge = true) => {
    const next = {
      allowNudge,
      cols: Math.max(2, Math.min(300, Number(nextCols) || cols)),
      rows: Math.max(2, Math.min(200, Number(nextRows) || rows)),
    };
    // A hidden tab can report a collapsed viewport; keep the last real size.
    if (
      lastApplied &&
      lastApplied.cols >= 20 &&
      lastApplied.rows >= 6 &&
      (next.cols < 20 || next.rows < 6)
    ) {
      return;
    }
    if (sameSize(next, lastApplied) && next.allowNudge === false) return pumpStty();
      if (sameSize(next, lastApplied)) {
      // Force SIGWINCH: stty(rows-1) [or cols-1], wait, then stty(real).
      if (redraw && sameSize(redraw.final, next)) {
        pumpStty();
        return;
      }
      redraw = { nudge: nudgeSize(next), final: next, phase: 'nudge' };
      pumpStty();
      return;
    }
    queuedResize = next;
    pumpStty();
  };

  const shutdown = (reason) => {
    if (dead) return;
    dead = true;
    if (idleTimer) clearTimeout(idleTimer);
    if (ptyWaitTimer) clearTimeout(ptyWaitTimer);
    queuedResize = null;
    redraw = null;
    broadcast(TERMINAL_FRAME.EXIT, JSON.stringify({ reason }));
    try { child.stdin.end(); } catch { /* noop */ }
    try { child.kill('SIGHUP'); } catch { /* noop */ }
    setTimeout(() => { try { child.kill('SIGKILL'); } catch { /* noop */ } }, 1000).unref();
    for (const socket of clients) socket.destroy();
    server.close();
    try { unlinkSync(sock); } catch { /* absent */ }
    setTimeout(() => process.exit(0), 150).unref();
  };

  child.stdout.on('data', appendOutput);
  child.stderr.on('data', appendOutput);
  child.on('error', (error) => appendOutput(`\r\n[terminal error: ${String(error?.message || error)}]\r\n`));
  child.on('close', (code, signal) => shutdown(`pty exit ${code ?? ''} ${signal || ''}`.trim()));

  const server = net.createServer((socket) => {
    clients.add(socket);
    resetIdle();
    socket.setKeepAlive(true, 60_000);
    let offsetProtocol = false;
    const parse = createTerminalFrameParser((type, payload) => {
      if (dead) return;
      if (type === TERMINAL_FRAME.ATTACH) {
        if (attached.has(socket)) return;
        let hello;
        try { hello = JSON.parse(payload.toString('utf8')); } catch { return; }
        if (!hello || typeof hello !== 'object') return;
        offsetProtocol = Object.hasOwn(hello, 'offset');
        const first = outputOffset - ring.length;
        let start = hello.replay ? first : outputOffset;
        let recovery = false;
        if (offsetProtocol) {
          start = hello.offset;
          if (!Number.isSafeInteger(start) || start < first || start > outputOffset) {
            start = first;
            recovery = true;
            socket.write(encodeTerminalFrame(TERMINAL_FRAME.RESYNC, JSON.stringify({ type: 'resync', offset: first })));
          }
        }
        // Socket writes are queued synchronously before this view joins live output.
        if (start < outputOffset)
          socket.write(encodeTerminalFrame(TERMINAL_FRAME.OUTPUT, ring.subarray(start - first)));
        attached.add(socket);
        if (recovery) {
          recoveryRedraw = true;
          pumpStty();
        }
      } else if (type === TERMINAL_FRAME.INPUT) {
        try { child.stdin.write(payload); } catch { /* noop */ }
      } else if (type === TERMINAL_FRAME.RESIZE) {
        try {
          const next = JSON.parse(payload.toString('utf8'));
          resize(next.cols, next.rows, !offsetProtocol);
        } catch { /* ignore malformed resize */ }
      } else if (type === TERMINAL_FRAME.KILL) {
        shutdown('killed');
      }
    });
    socket.on('data', (chunk) => {
      try { parse(chunk); } catch { socket.destroy(); }
    });
    socket.on('error', () => { clients.delete(socket); });
    socket.on('close', () => { clients.delete(socket); attached.delete(socket); resetIdle(); });
  });

  server.on('error', (error) => {
    // Another helper won the bind race. Its socket belongs to the live
    // session, so this loser must not unlink that path or leave a shell.
    if (error?.code !== 'EADDRINUSE') {
      try { unlinkSync(sock); } catch { /* noop */ }
    }
    try { child.kill('SIGHUP'); } catch { /* noop */ }
    process.exit(0);
  });
  server.listen(sock, () => {
    try { chmodSync(sock, 0o600); } catch { /* best effort */ }
    resetIdle();
    resize(cols, rows);
  });
}

if (process.argv[2] === '--launch') {
  const sid = process.argv[3];
  const cols = Number(process.argv[4]);
  const rows = Number(process.argv[5]);
  const child = spawn(process.execPath, [WORKER_FILE, '--worker', sid, String(cols), String(rows)], {
    cwd: REPO_ROOT,
    detached: true,
    stdio: 'ignore',
  });
  child.unref();
  process.exit(0);
}

if (process.argv[2] === '--worker') {
  runWorker(process.argv[3], Number(process.argv[4]), Number(process.argv[5]));
}
