#!/usr/bin/env bash
# Stop the PM2 app named `lemma` (opposite of scripts/start.sh).
# Usage: bash scripts/stop.sh
# Use `npx pm2 delete lemma` instead if you want it removed from PM2's list entirely.
set -euo pipefail
cd "$(dirname "$0")/.."

run_pm2() {
  if command -v pm2 &>/dev/null; then
    command pm2 "$@"
  elif [ -d node_modules/pm2 ]; then
    npx pm2 "$@"
  else
    echo "pm2 not found. Run from repo after npm install, or install pm2 globally." >&2
    exit 1
  fi
}

if ! run_pm2 describe lemma &>/dev/null; then
  echo "No PM2 process named lemma."
  exit 0
fi

run_pm2 stop lemma
run_pm2 save

echo "lemma stopped. Start again with bash scripts/start.sh"
