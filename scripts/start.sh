#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."

# Usage: ./scripts/start.sh [development|production]
# Development (default) enables the integrated terminal; production disables it.
MODE="${1:-development}"
case "$MODE" in
  development) export LEAN_TERMINAL=enabled ;;
  production)  export LEAN_TERMINAL=disabled ;;
  *) echo "Usage: $0 [development|production]" >&2; exit 2 ;;
esac

# Non-interactive boots (Windows logon) do not read .bashrc, where Node is added to PATH.
for d in "$HOME"/.local/node-v*/bin; do
  if [ -x "$d/node" ]; then
    export PATH="$d:$PATH"
  fi
done

# Optional MySQL (see server/lean/fetchLemmaMysql.js, server/app.js):

# Multi-processing: default 2 workers; set LEAN_NUM_THREADS=max, 2, 1, etc.
# One stuck request blocks one worker; others keep serving. Change count: pm2 delete lemma; ./scripts/start.sh
#
# PM2: use global if present; otherwise local via npx (install if missing).
# Prefer project-local PM2 (no sudo for global npm; version pinned in package.json).
run_pm2() {
  if command -v pm2 &>/dev/null; then
    command pm2 "$@"
  elif [ -d node_modules/pm2 ]; then
    npx pm2 "$@"
  else
    echo "pm2 not found, installing..."
    npm install pm2
    npx pm2 "$@"
  fi
}

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [ "$LEAN_NUM_THREADS" = max ]; then
  PM2_INSTANCES=max
elif [ "$LEAN_NUM_THREADS" = 1 ]; then
  PM2_INSTANCES=1
elif [[ "$LEAN_NUM_THREADS" =~ ^[1-9][0-9]*$ ]]; then
  PM2_INSTANCES="$LEAN_NUM_THREADS"
else
  echo "LEAN_NUM_THREADS='$LEAN_NUM_THREADS' not recognized; using 2" >&2
  PM2_INSTANCES=2
fi

if run_pm2 describe lemma &>/dev/null; then
  # Apply a mode change to an already-running PM2 process.
  run_pm2 restart lemma --update-env
else
  run_pm2 start server/app.js --name lemma -i "$PM2_INSTANCES"
fi
run_pm2 save

# A systemd unit only runs when systemd is pid 1. This WSL distro boots with /init,
# so the Windows logon task in scripts/boot.sh is what starts the server after a reboot.
if [ "$(ps -p 1 -o comm= 2>/dev/null || true)" = systemd ]; then
  run_pm2 startup || true
fi
