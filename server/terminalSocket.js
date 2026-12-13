/**
 * WebSocket adapter for persistent terminal sessions.
 *
 * Browser text/binary messages are raw keystrokes except the existing 5-byte
 * resize frame `[1, cols_hi, cols_lo, rows_hi, rows_lo]`. A JSON text frame
 * `{"type":"attach","offset":N}` resumes output at byte N. Legacy clients can
 * send `{"type":"attach","replay":true}` for a full retained replay.
 * `{"type":"redraw"}` requests a foreground application repaint.
 *
 * Server browser frames are raw output bytes. A text ready frame advertises
 * redraw support after attach. A text resync frame announces
 * the retained starting offset before replay. The text control frame
 * `{"type":"exit","reason":...}` tells the client the shell actually ended.
 */
import {
  connectTerminalSession,
  createTerminalFrameParser,
  encodeTerminalFrame,
  TERMINAL_FRAME,
  validTerminalSessionId,
} from './terminalSession.js';

const REDRAW_DELAY_MS = 250;

export async function attachTerminalPty(ws, req) {
  let url;
  try { url = new URL(req.url, 'http://localhost'); } catch { url = new URL('http://localhost/'); }
  const sid = url.searchParams.get('sid') || '';
  if (!validTerminalSessionId(sid)) {
    ws.close(1008, 'invalid terminal session');
    return;
  }
  const cols = Math.max(2, Math.min(300, Number(url.searchParams.get('cols')) || 80));
  const rows = Math.max(2, Math.min(200, Number(url.searchParams.get('rows')) || 24));

  // Register before the first await: the browser sends ATTACH immediately
  // after open, while a cold helper may still be starting. Dropping that
  // frame used to make the first screen/replay nondeterministic.
  const pending = [];
  let closed = false;
  let upstream = null;
  let drainTimer = null;
  let attached = false;
  let viewport = { cols, rows };
  let redrawTimer = null;
  let nudged = false;

  function resizeUpstream(size) {
    upstream.write(encodeTerminalFrame(TERMINAL_FRAME.RESIZE, JSON.stringify(size)));
  }

  function detachUpstream() {
    clearTimeout(redrawTimer);
    redrawTimer = null;
    if (!upstream || !upstream.writable) return;
    // A view can disconnect during the nudge. Restore the real size before
    // closing the helper connection so the shared shell keeps its viewport.
    if (nudged) {
      nudged = false;
      upstream.end(encodeTerminalFrame(TERMINAL_FRAME.RESIZE, JSON.stringify(viewport)));
    } else {
      upstream.destroy();
    }
  }

  function requestRedraw() {
    if (!attached || closed || !upstream?.writable || redrawTimer) return;
    // This also works with detached helpers that predate the redraw control.
    // Leave time for their original resync nudge, then hold the new size long
    // enough for ncurses to observe it before restoring the requested size.
    redrawTimer = setTimeout(() => {
      if (closed || !upstream?.writable) return;
      const rows = viewport.rows > 6 ? viewport.rows - 1 : viewport.rows + 1;
      resizeUpstream({ cols: viewport.cols, rows });
      nudged = true;
      redrawTimer = setTimeout(() => {
        redrawTimer = null;
        if (!closed && upstream?.writable) resizeUpstream(viewport);
        nudged = false;
      }, REDRAW_DELAY_MS);
    }, REDRAW_DELAY_MS);
  }

  ws.on('message', (msg, isBinary) => {
    if (closed) return;
    if (!upstream) { pending.push([msg, isBinary]); return; }
    handleBrowserMessage(msg, isBinary);
  });
  ws.on('close', () => {
    // Detach only. The helper keeps the shell and its output ring alive.
    closed = true;
    if (drainTimer) clearInterval(drainTimer);
    detachUpstream();
  });
  ws.on('error', () => {
    closed = true;
    if (drainTimer) clearInterval(drainTimer);
    detachUpstream();
  });

  try {
    upstream = await connectTerminalSession(sid, cols, rows);
  } catch (error) {
    try { ws.send(JSON.stringify({ type: 'exit', reason: String(error?.message || error) })); } catch { /* noop */ }
    ws.close(1011, 'terminal unavailable');
    return;
  }
  if (closed) { upstream.destroy(); return; }

  const closeBoth = () => {
    if (closed) return;
    closed = true;
    if (drainTimer) clearInterval(drainTimer);
    detachUpstream();
    try { ws.close(); } catch { /* noop */ }
  };

  const parse = createTerminalFrameParser((type, payload) => {
    if (ws.readyState !== 1) return;
    if (type === TERMINAL_FRAME.OUTPUT && attached) {
      try {
        ws.send(payload);
        if (ws.bufferedAmount > 256 * 1024) upstream.pause();
      } catch { closeBoth(); }
    } else if (type === TERMINAL_FRAME.RESYNC && attached) {
      try {
        ws.send(payload.toString('utf8'));
        requestRedraw();
      } catch { closeBoth(); }
    } else if (type === TERMINAL_FRAME.EXIT) {
      let reason = 'pty exited';
      try { reason = JSON.parse(payload.toString('utf8')).reason || reason; } catch { /* noop */ }
      try { ws.send(JSON.stringify({ type: 'exit', reason })); } catch { /* noop */ }
      closeBoth();
    }
  });
  upstream.on('data', (chunk) => {
    try { parse(chunk); } catch { closeBoth(); }
  });
  const drain = () => {
    if (!closed && ws.bufferedAmount < 64 * 1024 && upstream.isPaused()) upstream.resume();
  };
  drainTimer = setInterval(drain, 32);
  if (drainTimer.unref) drainTimer.unref();
  upstream.on('error', closeBoth);
  upstream.on('close', closeBoth);

  function handleBrowserMessage(msg, isBinary) {
    if (closed || !upstream?.writable) return;
    // ws 7.x gives text frames as strings and no `isBinary` argument.
    const firstByte = typeof msg === 'string' ? msg.charCodeAt(0) : msg?.[0];
    if (!isBinary && firstByte === 123 /* `{` */) {
      try {
        const control = JSON.parse(msg.toString('utf8'));
        if (control.type === 'attach') {
          if (attached) return;
          const hello = { replay: !!control.replay };
          if (Object.hasOwn(control, 'offset')) {
            hello.offset = control.offset;
            if (!Object.hasOwn(control, 'replay')) hello.replay = control.offset === 0;
          }
          upstream.write(encodeTerminalFrame(TERMINAL_FRAME.ATTACH, JSON.stringify(hello)));
          attached = true;
          if (ws.readyState === 1) ws.send(JSON.stringify({ type: 'ready', redraw: true }));
          return;
        }
        if (control.type === 'redraw') {
          requestRedraw();
          return;
        }
      } catch { /* not JSON: treat as keystrokes */ }
    }
    if (Buffer.isBuffer(msg) && msg.length === 5 && msg[0] === 1) {
      const next = { cols: msg.readUInt16BE(1), rows: msg.readUInt16BE(3) };
      if (viewport.cols >= 20 && viewport.rows >= 6 && (next.cols < 20 || next.rows < 6)) return;
      viewport = {
        cols: Math.max(2, Math.min(300, next.cols || cols)),
        rows: Math.max(2, Math.min(200, next.rows || rows)),
      };
      if (!nudged) resizeUpstream(viewport);
      return;
    }
    try { upstream.write(encodeTerminalFrame(TERMINAL_FRAME.INPUT, msg)); } catch { /* noop */ }
  }
  for (const [msg, isBinary] of pending.splice(0)) handleBrowserMessage(msg, isBinary);

  try { ws._socket?.setKeepAlive(true, 60_000); } catch { /* noop */ }
  try { ws._socket?.setTimeout(0); } catch { /* noop */ }
}
