#!/usr/bin/env bash
# ensure the remote git repo is up to date before sync:
# ssh "$REMOTE_MYSQL_USER@$REMOTE_MYSQL_HOST" "git -C github/lean pull"
# ssh "$REMOTE_MYSQL_USER@$REMOTE_MYSQL_HOST" "git -C github/py pull"
# Synchronize local MySQL (axiom) data to the remote server. Two modes:
#
# 1. lemma mode (scoped upsert of axiom.lemma rows):
#   bash scripts/synchronize.sh Real.Eq_0.Lim.of.LtAbs.GtInftySup Lemma/Tensor/Eq/Foo/of/Bar.lean ...
#   bash scripts/synchronize.sh -n <modules...>     # dry run: only report what would change
#   The bare names lemma, mathlib, fingerprint, inverted, docstring, and unicode are
#   whole-table replaces, not module names.
#   - modules: dotted names or Lemma/....lean paths (*.echo.lean is rejected)
#   - only rows for the given modules are sent, as INSERT ... ON DUPLICATE KEY UPDATE
#     keyed on module, inside one transaction.
#     Nothing is deleted, dropped, truncated or copied as a file.
#   - after the push the row checksums (MD5 over all non-key columns, and over `lemma`) of the
#     remote rows are compared with the local ones; the exit status is 1 on any mismatch.
#
# 2. mathlib mode (whole-table push of axiom.mathlib, built by scripts/mathlib.sh + scripts/run_mathlib_latex.mjs):
#   bash scripts/synchronize.sh mathlib           # full push + verify
#   bash scripts/synchronize.sh mathlib -n        # dry run: only compare local/remote state
#   - replaces the whole remote table: mysqldump (DROP+CREATE+INSERT) streamed gzipped through ssh.
#   - both sides are fingerprinted (row count + BIT_XOR(CRC32(all columns))); equal fingerprints
#     skip the push, mismatched fingerprints after the push fail with exit 1.
#
# 3. axiom mode (site tables the Node app reads):
#   bash scripts/synchronize.sh axiom
#   bash scripts/synchronize.sh axiom -n
#   - tables: lemma, docstring, fingerprint, inverted, unicode, mathlib
#   - CHECKSUM TABLE on both sides; a mismatch replaces those tables from a mysqldump.
#   - a missing remote table is a mismatch, so the dump creates it.
#
# environment (never printed, never hardcoded):
#   REMOTE_MYSQL_USER  ssh user and MySQL user on the remote host
#   REMOTE_MYSQL_PWD   MySQL password of that user on the remote host
#   REMOTE_MYSQL_HOST  remote host
#   REMOTE_MYSQL_PORT  remote MySQL port (default 3306)
#   If one is unset and powershell.exe is reachable (WSL), it is read from the Windows environment.
#   Local MySQL: MYSQL_HOST (127.0.0.1), MYSQL_PORT (3306), LOCAL_MYSQL_USER (prod), MYSQL_PWD.
#   SSH_OPTS: extra ssh options (default: -o BatchMode=yes, so ssh never prompts).
#   SSH_CMD: ssh executable (default: ssh; in WSL use SSH_CMD=ssh.exe to reuse the Windows keys/known_hosts).
set -u
cd "$(dirname "$0")/.." || exit 1

usage() { sed -n '2,/^set -u$/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; }

DRY=0
RAW=()
while [ $# -gt 0 ]; do
  case "$1" in
    -n|--dry-run) DRY=1 ;;
    -h|--help) usage; exit 0 ;;
    *) RAW+=("$1") ;;
  esac
  shift
done
if [ ${#RAW[@]} -eq 0 ]; then usage >&2; exit 2; fi

# ---- credentials ---------------------------------------------------------
env_or_ps() {
  local v=${!1:-}
  if [ -z "$v" ] && command -v powershell.exe >/dev/null 2>&1; then
    v=$(powershell.exe -NoProfile -Command "[Environment]::GetEnvironmentVariable('$1')" 2>/dev/null | tr -d '\r\n')
  fi
  printf '%s' "$v"
}
R_USER=$(env_or_ps REMOTE_MYSQL_USER)
R_PWD=$(env_or_ps REMOTE_MYSQL_PWD)
R_HOST=$(env_or_ps REMOTE_MYSQL_HOST)
R_PORT=$(env_or_ps REMOTE_MYSQL_PORT); R_PORT=${R_PORT:-3306}
for v in R_USER R_PWD R_HOST; do
  if [ -z "${!v}" ]; then echo "ERROR: REMOTE_MYSQL_${v#R_} is not set" >&2; exit 2; fi
done
if [[ "$R_USER$R_HOST$R_PORT" =~ [[:space:]\'\"\\\;\`\$\&\|\<\>\(\)] ]]; then echo "ERROR: unsafe characters in remote user/host/port" >&2; exit 2; fi
SSH_OPTS=${SSH_OPTS:--o BatchMode=yes}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
chmod 700 "$tmp"

# ---- local mysql ---------------------------------------------------------
{
  echo "[client]"
  echo "host=${MYSQL_HOST:-127.0.0.1}"
  echo "port=${MYSQL_PORT:-3306}"
  echo "user=${LOCAL_MYSQL_USER:-prod}"
  [ -n "${MYSQL_PWD:-}" ] && printf 'password="%s"\n' "$(printf '%s' "$MYSQL_PWD" | sed 's/[\\"]/\\&/g')"
  echo "default-character-set=utf8mb4"
} > "$tmp/local.cnf"
local_mysql() { env -u MYSQL_PWD mysql --defaults-extra-file="$tmp/local.cnf" -D axiom "$@"; }

# ---- remote mysql (script and password travel through ssh's encrypted stdin) -------
remote_mysql() {   # SQL on stdin, mysql flags as arguments
  local sql d1 d2 pw
  sql=$(cat)
  d1="EOF_CNF_$RANDOM$RANDOM"; d2="EOF_SQL_$RANDOM$RANDOM"
  pw=$(printf '%s' "$R_PWD" | sed 's/[\\"]/\\&/g')
  {
    echo "umask 077; cnf=\$(mktemp) || exit 1; trap 'rm -f \"\$cnf\"' EXIT"
    echo "cat > \"\$cnf\" <<'$d1'"
    printf '[client]\nuser=%s\npassword="%s"\nport=%s\ndefault-character-set=utf8mb4\n' "$R_USER" "$pw" "$R_PORT"
    echo "$d1"
    echo "M=/usr/local/mysql/bin/mysql; [ -x \"\$M\" ] || M=mysql"
    echo "\"\$M\" --defaults-extra-file=\"\$cnf\" -D axiom $* <<'$d2'"
    printf '%s\n' "$sql"
    echo "$d2"
  } | ${SSH_CMD:-ssh} $SSH_OPTS "$R_USER@$R_HOST" bash -s
}

# gzipped SQL on stdin → remote mysql (credentials stay on the ssh stdin, never echoed)
apply_dump() {
  local pw remote_cmd
  pw=$(printf '%s' "$R_PWD" | sed 's/[\\"]/\\&/g')
  remote_cmd=$(cat <<EOF
umask 077; cnf=\$(mktemp) || exit 1; trap 'rm -f "\$cnf"' EXIT
printf '[client]\nuser=$R_USER\npassword="$pw"\nport=$R_PORT\ndefault-character-set=utf8mb4\n' > "\$cnf"
M=/usr/local/mysql/bin/mysql; [ -x "\$M" ] || M=mysql
set -o pipefail
gunzip | "\$M" --defaults-extra-file="\$cnf" -D axiom
EOF
)
  gzip -1 | ${SSH_CMD:-ssh} $SSH_OPTS "$R_USER@$R_HOST" "$remote_cmd"
}

dump_flags=(--single-transaction --no-tablespaces --set-gtid-purged=OFF --max_allowed_packet=8M --net_buffer_length=1M)

# =========================================================================
# mode: mathlib — whole-table push
# =========================================================================
sync_mathlib() {
  local_dump() { env -u MYSQL_PWD mysqldump --defaults-extra-file="$tmp/local.cnf" "$@" axiom mathlib; }

  # fingerprint: row count + xor-folded CRC32 over every column
  fingerprint() {
    cat <<'SQL'
SELECT CONCAT(CAST(COUNT(*) AS CHAR), ':',
  IFNULL(CAST(BIT_XOR(CRC32(CONCAT_WS('#', name, IFNULL(`type`,''), IFNULL(instImplicit,''), IFNULL(strictImplicit,''), IFNULL(`implicit`,''), IFNULL(`default`,''), IFNULL(CAST(given AS CHAR),''), IFNULL(CAST(imply AS CHAR),'')))) AS CHAR), ''))
FROM mathlib;
SQL
  }

  echo "remote = $R_USER@$R_HOST (mysql port $R_PORT)"

  L_FP=$(fingerprint | local_mysql -N -B --raw) || exit 1
  echo "local  mathlib: $L_FP"

  R_FP=$(fingerprint | remote_mysql -s -N -B | tail -1) || { echo "ERROR: remote query failed (ssh/mysql/auth)" >&2; exit 1; }
  echo "remote mathlib: $R_FP"

  if [ "$L_FP" == "$R_FP" ]; then echo "OK: already in sync"; exit 0; fi
  if [ $DRY -eq 1 ]; then echo "dry run: would push the whole table"; exit 0; fi

  # --max_allowed_packet=8M: keep multi-row INSERT packets well under the remote limit (16M)
  local_dump "${dump_flags[@]}" | apply_dump \
    || { echo "ERROR: remote apply failed" >&2; exit 1; }

  R_FP=$(fingerprint | remote_mysql -s -N -B | tail -1) || { echo "ERROR: remote verification query failed" >&2; exit 1; }
  echo "remote mathlib after: $R_FP"
  if [ "$L_FP" == "$R_FP" ]; then
    echo "OK: mathlib synchronized"
  else
    echo "FAILED: fingerprints differ after push" >&2; exit 1
  fi
}

# =========================================================================
# mode: lemma — scoped upsert of axiom.lemma rows by module
# =========================================================================
sync_lemma() {
  # ---- modules -----------------------------------------------------------
  declare -A seen
  MODULES=()
  for m in "${RAW[@]}"; do
    m=${m//\\//}
    m=${m%.lean}
    case "$m" in *.echo) echo "ERROR: skip echo sidecar: $m" >&2; exit 2 ;; esac
    if [[ "$m" == *Lemma/* ]]; then m=${m#*Lemma/}; fi
    m=${m#./}
    m=${m//\//.}
    if [[ -z "$m" || "$m" =~ [[:space:]\"\\\;\`] ]]; then echo "ERROR: bad module name: $m" >&2; exit 2; fi
    if [ -z "${seen[$m]+x}" ]; then seen[$m]=1; MODULES+=("$m"); fi
  done
  in_list=""
  for m in "${MODULES[@]}"; do in_list+="${in_list:+,}'${m//\'/\'\'}'"; done   # ' occurs in names like RotaryMatrix'

  cols="CAST(imports AS CHAR), CAST(\`open\` AS CHAR), IFNULL(CAST(set_option AS CHAR),'<NULL>'), CAST(preamble AS CHAR), CAST(lemma AS CHAR), IFNULL(CAST(meta AS CHAR),'<NULL>'), CAST(\`date\` AS CHAR)"
  checksum_sql="SELECT '#count', CAST(COUNT(*) AS CHAR), '' FROM lemma
UNION ALL SELECT module, MD5(CONCAT_WS('#', $cols)), MD5(CAST(lemma AS CHAR)) FROM lemma WHERE module IN ($in_list);"

  declare -A L_ROW L_LEM R_ROW R_LEM RB_ROW
  fill() {  # name-prefix, count-var ; reads tab-separated lines on stdin
    local pfx=$1 cvar=$2 mod row lem
    while IFS=$'\t' read -r mod row lem; do
      [ -n "$mod" ] || continue
      if [ "$mod" == "#count" ]; then printf -v "$cvar" '%s' "$row"; continue; fi
      case "$pfx" in
        L) L_ROW[$mod]=$row; L_LEM[$mod]=$lem ;;
        B) RB_ROW[$mod]=$row ;;
        R) R_ROW[$mod]=$row; R_LEM[$mod]=$lem ;;
      esac
    done
  }

  echo "${#MODULES[@]} module(s), remote = $R_USER@$R_HOST (mysql port $R_PORT)"

  # 1. local checksums, must all exist
  L_COUNT=""
  fill L L_COUNT < <(printf '%s\n' "$checksum_sql" | local_mysql -N -B --raw)
  missing=0
  for m in "${MODULES[@]}"; do
    if [ -z "${L_ROW[$m]+x}" ]; then echo "ERROR: no local row for module=$m (run: node scripts/echo.mjs $m)" >&2; missing=1; fi
  done
  [ $missing -eq 0 ] || exit 1

  # 2. remote state before
  RB_COUNT=""
  out=$(printf '%s\n' "$checksum_sql" | remote_mysql -s -N -B) || { echo "ERROR: remote query failed (ssh/mysql/auth)" >&2; exit 1; }
  fill B RB_COUNT <<< "$out"
  echo "remote rows before: $RB_COUNT"
  new=0; changed=0
  for m in "${MODULES[@]}"; do
    if [ -z "${RB_ROW[$m]+x}" ]; then st=new; new=$((new + 1))
    elif [ "${RB_ROW[$m]}" == "${L_ROW[$m]}" ]; then st=unchanged
    else st=changed; changed=$((changed + 1)); fi
    echo "  before  $st  $m"
  done
  if [ $DRY -eq 1 ]; then echo "dry run: nothing applied ($new new, $changed changed)"; exit 0; fi

  # 3. one transaction of INSERT ... ON DUPLICATE KEY UPDATE for exactly these rows
  ups="\`imports\`=VALUES(\`imports\`), \`open\`=VALUES(\`open\`), \`set_option\`=VALUES(\`set_option\`), \`preamble\`=VALUES(\`preamble\`), \`lemma\`=VALUES(\`lemma\`), \`meta\`=VALUES(\`meta\`), \`date\`=VALUES(\`date\`)"
  gen_sql="SELECT CONCAT('INSERT INTO lemma (module, imports, \`open\`, set_option, preamble, lemma, meta, \`date\`) VALUES (',
    QUOTE(module), ',', QUOTE(CAST(imports AS CHAR)), ',', QUOTE(CAST(\`open\` AS CHAR)), ',',
    QUOTE(CAST(set_option AS CHAR)), ',', QUOTE(CAST(preamble AS CHAR)), ',', QUOTE(CAST(lemma AS CHAR)), ',',
    QUOTE(CAST(meta AS CHAR)), ',', QUOTE(CAST(\`date\` AS CHAR)), ') ON DUPLICATE KEY UPDATE $ups;')
FROM lemma WHERE module IN ($in_list) ORDER BY module;"
  {
    echo "SET NAMES utf8mb4;"
    echo "START TRANSACTION;"
    printf '%s\n' "$gen_sql" | local_mysql -N -B --raw
    echo "COMMIT;"
  } > "$tmp/upsert.sql"
  n_ins=$(grep -c '^INSERT INTO lemma' "$tmp/upsert.sql")
  if [ "$n_ins" -ne "${#MODULES[@]}" ]; then echo "ERROR: generated $n_ins statements for ${#MODULES[@]} modules, aborting" >&2; exit 1; fi
  remote_mysql < "$tmp/upsert.sql" || { echo "ERROR: remote apply failed (transaction not committed)" >&2; exit 1; }

  # 4. verify
  R_COUNT=""
  out=$(printf '%s\n' "$checksum_sql" | remote_mysql -s -N -B) || { echo "ERROR: remote verification query failed" >&2; exit 1; }
  fill R R_COUNT <<< "$out"
  echo "remote rows after: $R_COUNT (expected $((RB_COUNT + new)))"
  bad=0
  [ "$R_COUNT" == "$((RB_COUNT + new))" ] || { echo "ERROR: unexpected remote row count" >&2; bad=1; }
  for m in "${MODULES[@]}"; do
    if [ "${R_ROW[$m]:-}" == "${L_ROW[$m]}" ] && [ "${R_LEM[$m]:-}" == "${L_LEM[$m]}" ]; then
      echo "  after   OK        $m  (row ${L_ROW[$m]:0:8}, lemma ${L_LEM[$m]:0:8})"
    else
      echo "  after   MISMATCH  $m"; bad=1
    fi
  done
  [ $bad -eq 0 ] && echo "OK: ${#MODULES[@]} row(s) synchronized" || { echo "FAILED" >&2; exit 1; }
}

# =========================================================================
# mode: axiom — replace the tables the Node app reads
# =========================================================================
AXIOM_TABLES=(lemma docstring fingerprint inverted unicode mathlib)

sync_axiom() {
  if [ ${#RAW[@]} -ne 1 ]; then echo "ERROR: axiom mode takes no further arguments" >&2; exit 2; fi
  axiom_fp() { echo "CHECKSUM TABLE ${AXIOM_TABLES[*]};"; }
  echo "remote = $R_USER@$R_HOST (mysql port $R_PORT)"
  echo "tables: ${AXIOM_TABLES[*]}"
  L_FP=$(axiom_fp | local_mysql -N -B --raw | tr '\n' ';') || exit 1
  echo "local  axiom: $L_FP"
  if R_FP=$(axiom_fp | remote_mysql -s -N -B | tr '\n' ';'); then
    echo "remote axiom: $R_FP"
  else
    R_FP="missing"
    echo "remote axiom: missing (checksum failed or a table is absent)"
  fi
  if [ "$L_FP" == "$R_FP" ]; then echo "OK: already in sync"; exit 0; fi
  if [ $DRY -eq 1 ]; then echo "dry run: would replace ${AXIOM_TABLES[*]}"; exit 0; fi
  env -u MYSQL_PWD mysqldump --defaults-extra-file="$tmp/local.cnf" "${dump_flags[@]}" axiom "${AXIOM_TABLES[@]}" \
    | apply_dump \
    || { echo "ERROR: remote apply failed" >&2; exit 1; }
  R_FP=$(axiom_fp | remote_mysql -s -N -B | tr '\n' ';') || { echo "ERROR: remote verification query failed" >&2; exit 1; }
  echo "remote axiom after: $R_FP"
  if [ "$L_FP" == "$R_FP" ]; then
    echo "OK: axiom synchronized"
  else
    echo "FAILED: checksums differ after push" >&2; exit 1
  fi
}

# One whole table. `lemma` here is the table, not a module name.
sync_named_table() {
  local table="${RAW[0]}"
  if [ ${#RAW[@]} -ne 1 ]; then echo "ERROR: $table takes no further arguments" >&2; exit 2; fi
  table_fp() { echo "CHECKSUM TABLE \`$table\`;"; }
  echo "remote = $R_USER@$R_HOST (mysql port $R_PORT)"
  L_FP=$(table_fp | local_mysql -N -B --raw | tr '\n' ';') || exit 1
  echo "local  $table: $L_FP"
  if R_FP=$(table_fp | remote_mysql -s -N -B | tr '\n' ';'); then
    echo "remote $table: $R_FP"
  else
    R_FP="missing"
    echo "remote $table: missing (checksum failed or the table is absent)"
  fi
  if [ "$L_FP" == "$R_FP" ]; then echo "OK: $table already in sync"; exit 0; fi
  if [ $DRY -eq 1 ]; then echo "dry run: would replace $table"; exit 0; fi
  env -u MYSQL_PWD mysqldump --defaults-extra-file="$tmp/local.cnf" "${dump_flags[@]}" axiom "$table" \
    | apply_dump \
    || { echo "ERROR: remote apply failed" >&2; exit 1; }
  R_FP=$(table_fp | remote_mysql -s -N -B | tr '\n' ';') || { echo "ERROR: remote verification query failed" >&2; exit 1; }
  echo "remote $table after: $R_FP"
  if [ "$L_FP" == "$R_FP" ]; then
    echo "OK: $table synchronized"
  else
    echo "FAILED: $table checksums differ after push" >&2; exit 1
  fi
}

# ---- dispatch ------------------------------------------------------------
case "${RAW[0]}" in
  mathlib)
    if [ ${#RAW[@]} -ne 1 ]; then echo "ERROR: mathlib mode takes no further arguments" >&2; exit 2; fi
    sync_mathlib
    ;;
  axiom)
    sync_axiom
    ;;
  lemma|docstring|fingerprint|inverted|unicode)
    sync_named_table
    ;;
  *)
    sync_lemma
    ;;
esac
