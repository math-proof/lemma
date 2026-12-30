#!/usr/bin/env bash
set -euo pipefail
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

# PM2: use global if present; otherwise local via npx (install if missing).
# Prefer project-local PM2 (no sudo for global npm; version pinned in package.json).
run_pm2() {
  if command -v pm2 &>/dev/null; then
    command pm2 "$@"
  elif [ -d node_modules/pm2 ]; then
    npx pm2 "$@"
  else
    echo "pm2 not found, installing..." >&2
    npm install pm2 >&2
    npx pm2 "$@"
  fi
}

# Keep Lean's thread budget independent of the single website worker.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
workers=$(run_pm2 jlist | node -e '
  const apps = JSON.parse(require("node:fs").readFileSync(0, "utf8"));
  console.log(apps.filter(app => app.name === "lemma").length);
')
if (( workers > 0 )); then
  # PM2 reports an error when scaling an already single-worker cluster to 1.
  if (( workers > 1 )); then
    run_pm2 scale lemma 1
  fi
  # Apply a mode change to an already-running PM2 process.
  run_pm2 restart lemma --update-env
else
  run_pm2 start server/app.js --name lemma -i 1
fi
run_pm2 save

# A systemd unit only runs when systemd is pid 1. This WSL distro boots with /init,
# so the Windows logon task in scripts/boot.sh is what starts the server after a reboot.
if [ "$(ps -p 1 -o comm= 2>/dev/null || true)" = systemd ]; then
  run_pm2 startup || true
fi
