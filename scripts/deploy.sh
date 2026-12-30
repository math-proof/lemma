#!/usr/bin/env bash
# Deploy this Node app onto the remote Linux account.
#
# Local and remote project path: ~/github/lean
# .git, node_modules, tmp, and env files are left in place. .lake is not
# uploaded: the remote has no Lean compiler. The Node app listens on port 80.
#
#   bash scripts/deploy.sh
#   bash scripts/deploy.sh [--full|--md|--vue|--server|--db|--lean|--ocr] [-n|--dry-run]
# --lean syncs Lean sources and the four derived search tables.
# --ocr syncs the embedded Node worker and assets/ocr INT8 runtime.
# Default: incremental. Combine scopes to select their union. --full forces all.
# --md syncs md/ including papers, without MySQL. See scripts/deploy.md.
#
# Steps: build dist/vue when needed, rsync paths selected by deployFiles.js,
# npm ci --omit=dev when the lockfile changed, apply scripts/sql/create/*.sql
# to isolated staging tables and compare their normalized definitions.
# One atomic swap publishes validated data and keeps changed schemas as
# <table>_backup_<UTC timestamp>_<run id>. Dry-run drops only its own stages.
#
# Credentials (never printed, never hardcoded):
#   REMOTE_MYSQL_USER  ssh user and MySQL user on the remote host
#   REMOTE_MYSQL_PWD   MySQL password of that user on the remote host
#   REMOTE_MYSQL_HOST  remote host
#   REMOTE_MYSQL_PORT  remote MySQL port (default 3306)
#   If one is unset and powershell.exe is reachable (WSL), it is read from
#   the Windows environment.
#   SSH_OPTS: extra ssh options (default: BatchMode, no prompt).
#   SSH_CMD: ssh executable (default: ssh).
#
# The deployed service sets LEAN_TERMINAL=disabled in /etc/lemma-node.env,
# disabling terminal HTTP/WebSocket access. Local start.sh defaults to
# development mode with the terminal enabled.
set -euo pipefail
cd "$(dirname "$0")/.."

DRY=0 FULL=0 modes=''
while [ $# -gt 0 ]; do
  case "$1" in
    --full) FULL=1 ;;
    --md|--vue|--server|--db|--lean|--ocr) modes="${modes:+$modes,}${1#--}" ;;
    -n|--dry-run) DRY=1 ;;
    -h|--help) sed -n '2,/^set -euo pipefail$/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "ERROR: unknown argument: $1" >&2; exit 2 ;;
  esac
  shift
done

env_or_ps() {
  local v=${!1:-}
  if [ -z "$v" ] && command -v powershell.exe >/dev/null 2>&1; then
    v=$(powershell.exe -NoProfile -Command "[Environment]::GetEnvironmentVariable('$1')" 2>/dev/null | tr -d '\r\n')
  fi
  printf '%s' "$v"
}
R_USER=$(env_or_ps REMOTE_MYSQL_USER)
R_HOST=$(env_or_ps REMOTE_MYSQL_HOST)
if (( FULL )) && [[ -n $modes ]]; then echo "--full cannot be combined with scopes" >&2; exit 2; fi
modes=${modes:-auto}
selected() { [[ $modes == auto || ,$modes, == *",$1,"* ]]; }
[[ $R_USER =~ ^[A-Za-z0-9_][A-Za-z0-9_.-]*$ && $R_HOST =~ ^[A-Za-z0-9][A-Za-z0-9_.-]*$ ]] ||
  { echo 'Set valid REMOTE_MYSQL_USER and REMOTE_MYSQL_HOST' >&2; exit 2; }
if selected db || selected lean; then
  R_PWD=$(env_or_ps REMOTE_MYSQL_PWD)
  R_PORT=$(env_or_ps REMOTE_MYSQL_PORT); R_PORT=${R_PORT:-3306}
  [[ -n $R_PWD && $R_PWD != *$'\n'* && $R_PWD != *$'\r'* && $R_PORT =~ ^[0-9]+$ ]] ||
    { echo 'Invalid remote database credentials or port' >&2; exit 2; }
fi
unset REMOTE_MYSQL_PWD
export SSH_CMD="${SSH_CMD:-ssh}"
export SSH_OPTS="${SSH_OPTS:--o BatchMode=yes -o ConnectTimeout=20}"
read -r -a SSH_OPT_ARR <<< "$SSH_OPTS"
ssh_remote() { "$SSH_CMD" "${SSH_OPT_ARR[@]}" "$R_USER@$R_HOST" "$@"; }

echo "remote = $R_USER@$R_HOST:~/github/lean"

umask 077
export RSYNC_RSH="$SSH_CMD $SSH_OPTS"
dest="$R_USER@$R_HOST"
key=$(printf '%s\0' "$dest" "$SSH_CMD" "$SSH_OPTS" github/lean | sha256sum | cut -d' ' -f1)
state="${XDG_STATE_HOME:-$HOME/.local/state}/lemma-deploy/$key"
mkdir -p "$state"
exec 9>"$state/lock"
flock -n 9 || { echo "Deployment already running for this destination" >&2; exit 1; }
npm_check=0 restart=0
if selected ocr && (( !DRY )) && [[ $modes != auto || -d assets/ocr ]]; then
  ssh_remote bash -s -- preflight < scripts/deployOcr.sh
fi
if [[ $modes != db ]]; then
  node scripts/deployFiles.js "$state" "$modes" "$DRY" "$FULL" "$dest"
  if (( !DRY )); then read -r npm_check restart ocr < "$state/actions"; fi
fi

if (( !DRY )) && [[ ${ocr:-0} != 0 ]]; then
  ssh_remote bash -s -- prepare < scripts/deployOcr.sh
fi

if (( npm_check )); then
  echo "remote npm ci"
  ssh_remote bash -s <<'EOF'
set -euo pipefail
cd "$HOME/github/lean"
NPM=/usr/local/bin/npm
[ -x "$NPM" ] || NPM=$(command -v npm)
lock=$(sha256sum package.json package-lock.json | sha256sum | awk 'NR==1 { print $1 }')
stamp=/var/lib/lemma-node/package-lock.sha256
mkdir -p /var/lib/lemma-node
prev=$(cat "$stamp" 2>/dev/null || true)
if [ "$lock" != "$prev" ] || [ ! -d node_modules/express ]; then
  "$NPM" ci --omit=dev
  printf '%s\n' "$lock" > "$stamp"
else
  echo "npm ci skipped (lockfile unchanged)"
fi
EOF
fi

# Separate schema planning, loading and atomic cutover from service startup.
if selected db || selected lean; then
  DB_STATE="$state/db-$R_PORT"
  mkdir -p "$DB_STATE"
  source scripts/deployMysql.sh
  deploy_mysql
fi

if (( restart )); then
  echo "point lemma-node at ~/github/lean and restart"
  ssh_remote bash -s <<'EOF'
set -euo pipefail
wd="$HOME/github/lean"
unit=/etc/systemd/system/lemma-node.service
test -f "$wd/server/app.js"
case "$wd" in
  *[!A-Za-z0-9/_.-]*) echo "ERROR: unsafe remote home path" >&2; exit 1 ;;
esac
if [ ! -f "$unit" ]; then
  echo "ERROR: $unit is missing" >&2
  exit 1
fi
if grep -q '^WorkingDirectory[[:space:]]*=' "$unit"; then
  sed -i "s|^WorkingDirectory[[:space:]]*=.*|WorkingDirectory=$wd|" "$unit"
else
  sed -i "/^\[Service\]/a WorkingDirectory=$wd" "$unit"
fi
# Migrate the old relative entry point without changing custom Node flags.
sed -i -E 's#^(ExecStart[[:space:]]*=[[:space:]]*/usr/local/bin/node[[:space:]]+)mjs/app\.mjs([[:space:]]|$)#\1server/app.js\2#' "$unit"
envfile=/etc/lemma-node.env
if ! grep -qE "^EnvironmentFile=.*${envfile//\//\\/}" "$unit"; then
  sed -i "/^\[Service\]/a EnvironmentFile=-$envfile" "$unit"
fi
systemctl daemon-reload
touch "$envfile"
chmod 600 "$envfile"
sed -i '/^PORT=/d; /^LEAN_TERMINAL=/d' "$envfile"
printf 'PORT=80\nLEAN_TERMINAL=disabled\n' >> "$envfile"
systemctl restart lemma-node
systemctl is-active lemma-node
EOF
fi

if (( !DRY )) && [[ $modes != db ]]; then
  mv "$state/files.next" "$state/files.json"
  mv "$state/pending.next" "$state/pending.json"
fi
echo "OK: ~/github/lean"
