# Sourced by deploy.sh. Each run owns only its random staging names.
# Use the same server for both SHOW CREATE statements so implicit defaults,
# character sets, keys and partition clauses have the same representation.
deploy_mysql() (
  set -euo pipefail
  umask 077
  local work run table stage ddl live canonical name type nullable defaulted extra sql
  local -a owned=() swaps=() obsolete=() tables=()
  local -A before=() counts=() schemas=() stages=()
  work=$(mktemp -d)
  run=$(date -u +%Y%m%d_%H%M%S)_$(od -An -N4 -tx1 /dev/urandom | tr -d ' ')
  cleanup_mysql() {
    local item
    for item in "${owned[@]}"; do
      remote_query "DROP TABLE IF EXISTS $item" || echo "Check leftover stage $item" >&2
    done
    rm -f "$work/client.cnf" "$work"/*.sql.gz
    rm -f "$work"/*.ids "$work"/{local.tsv,live.tsv,ids,apply.sql}
    rmdir "$work"
  }
  trap cleanup_mysql EXIT
  {
    echo '[client]'
    echo "host=${MYSQL_HOST:-127.0.0.1}"
    echo "port=${MYSQL_PORT:-3306}"
    echo "user=${LOCAL_MYSQL_USER:-prod}"
    if [[ -n ${MYSQL_PWD:-} ]]; then
      printf 'password="%s"\n' "$(printf %s "$MYSQL_PWD" | sed 's/[\\"]/\\&/g')"
    fi
    echo 'default-character-set=utf8mb4'
  } > "$work/client.cnf"
  local_mysql() { env -u MYSQL_PWD mysql --defaults-extra-file="$work/client.cnf" -D axiom -N -B -r "$@"; }
  # Send credentials on stdin, never as part of the SSH command line.
  remote_mysql() {
    { printf '%s\n' "$R_USER" "$R_PWD" "$R_PORT"; gzip -1; } | ssh_remote 'bash -c '\''set -euo pipefail
      umask 077
      read -r user; IFS= read -r pw; read -r port
      cnf=$(mktemp)
      trap "rm -f \"$cnf\"" EXIT
      pw=${pw//\\/\\\\}; pw=${pw//\"/\\\"}
      printf "[client]\nuser=%s\npassword=\"%s\"\nport=%s\ndefault-character-set=utf8mb4\n" "$user" "$pw" "$port" > "$cnf"
      M=/usr/local/mysql/bin/mysql; [ -x "$M" ] || M=mysql
      gzip -dc | "$M" --defaults-extra-file="$cnf" -D axiom -N -B -r --binary-mode --show-warnings'\'''
  }
  remote_query() { printf '%s;\n' "$1" | remote_mysql; }
  fail() { echo "ERROR: $table: $*" >&2; exit 1; }
  structure() {
    local ddl
    ddl=$(remote_query "SHOW CREATE TABLE $1" |
      sed -E '1s/^[^[:space:]]+[[:space:]]+CREATE TABLE `[^`]+` /CREATE TABLE /; /^\) ENGINE=/s/ AUTO_INCREMENT=[0-9]+//') || return 1
    # MySQL may spell out the inherited charset. Match only the column
    # prefix, leaving the collation, defaults and quoted comments intact.
    if grep -Eq '^\) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4( |$)' <<< "$ddl"; then
      sed -E 's/^(  `[^`]+` text) CHARACTER SET utf8mb4 (COLLATE utf8mb4_bin)( |,|$)/\1 \2\3/' <<< "$ddl"
    else
      printf '%s\n' "$ddl"
    fi
  }
  live_structure() {
    local engine
    engine=$(remote_query "SELECT IFNULL(MAX(ENGINE),'missing') FROM information_schema.TABLES WHERE TABLE_SCHEMA='axiom' AND TABLE_NAME='$1' AND TABLE_TYPE='BASE TABLE'")
    case "$engine" in
      missing) echo missing ;;
      InnoDB) structure "$1" ;;
      *) fail "unsupported engine $engine" ;;
    esac
  }
  columns() {
    echo "SELECT COLUMN_NAME,COLUMN_TYPE,IS_NULLABLE,COLUMN_DEFAULT IS NOT NULL,IF(EXTRA='', '-', EXTRA)
      FROM information_schema.COLUMNS WHERE TABLE_SCHEMA='axiom' AND TABLE_NAME='$1' ORDER BY ORDINAL_POSITION"
  }
  check_columns() {
    local source=$1 rows=$2 actual=$3 list='' missing=''
    local -A types=()
    [[ -n $rows ]] || fail "missing $source columns"
    while IFS=$'\t' read -r name type nullable defaulted extra; do
      [[ $name =~ ^[A-Za-z_][A-Za-z0-9_]*$ && -n $type ]] || fail "unsupported $source column $name"
      types[$name]=$type
      list="${list:+$list }$name"
    done <<< "$rows"
    while IFS=$'\t' read -r name type nullable defaulted extra; do
      [[ $name =~ ^[A-Za-z_][A-Za-z0-9_]*$ && -n $type ]] || fail "invalid canonical metadata"
      if [[ $extra != '-' && $extra != auto_increment ]]; then
        fail "unsupported canonical column attribute $name: $extra"
      fi
      if [[ -z ${types[$name]+x} ]]; then
        if [[ $source == local && ( $nullable != YES || $defaulted != 0 ) ]]; then
          fail "missing required local column $name"
        fi
        missing+=" $name"
      elif [[ $source == local && ${types[$name]} != "$type" ]]; then
        fail "local $name type ${types[$name]} differs from $type; migrate local data first"
      fi
      unset 'types[$name]'
    done <<< "$actual"
    if (( ${#types[@]} )); then
      # The old renderer stored fragments instead of header/declaration.
      # Its exact layout is known and remains available in the backup.
      [[ $source == live && $table == lemma &&
         $list == 'id module imports open set_option preamble lemma meta date' &&
         $missing == ' header declaration' ]] || fail "unmapped $source columns: ${!types[*]}"
    fi
  }
  guard_live() {
    local unsafe
    unsafe=$(remote_query "SELECT
      (SELECT COUNT(*) FROM information_schema.TRIGGERS WHERE TRIGGER_SCHEMA='axiom' AND EVENT_OBJECT_TABLE='$table') +
      (SELECT COUNT(*) FROM information_schema.KEY_COLUMN_USAGE WHERE REFERENCED_TABLE_NAME IS NOT NULL AND
       ((TABLE_SCHEMA='axiom' AND TABLE_NAME='$table') OR (REFERENCED_TABLE_SCHEMA='axiom' AND REFERENCED_TABLE_NAME='$table'))) +
      (SELECT COUNT(*) FROM information_schema.VIEWS WHERE TABLE_SCHEMA='axiom' AND TABLE_NAME='$table')")
    [[ $unsafe == 0 ]] || fail "view, trigger or foreign key requires manual migration"
  }

  if [[ ,${modes:-}, == *,lean,* && ,${modes:-}, != *,db,* ]]; then
    source scripts/deployLean.sh
    deploy_lean_rows
    exit 0
  fi
  for ddl in scripts/sql/create/*.sql; do
    table=$(basename "$ddl" .sql)
    [[ -f $ddl && $table =~ ^[a-z][a-z0-9_]{0,28}$ ]] || fail "invalid schema filename"
    stage=${table}_next_$run
    stages[$table]=$stage

    # Only canonical single-table InnoDB definitions are supported.
    [[ $(head -n1 "$ddl") == "CREATE TABLE \`$table\` (" ]] || fail "unexpected CREATE header"
    if grep -Eiq ';[[:space:]]*[^[:space:]]|FOREIGN KEY|REFERENCES | AS SELECT|DATA DIRECTORY|INDEX DIRECTORY' "$ddl"; then
      fail "unsupported DDL"
    fi
    sql=$(tail -n +2 "$ddl")
    sql=${sql%;}
    [[ $sql != *';'* && $sql == *'ENGINE=InnoDB'* ]] || fail "expected one InnoDB definition"
    # Hash deterministic INSERT statements, excluding dump headers and dates.
    # Keep the compressed snapshot for the load so it can never diverge from
    # the digest, even when a writer updates the local database mid-deploy.
    snapshot="$work/$table.sql.gz"
    env -u MYSQL_PWD mysqldump --defaults-extra-file="$work/client.cnf" \
      --single-transaction --no-create-info --complete-insert --skip-triggers \
      --order-by-primary --skip-add-locks --skip-disable-keys --no-tablespaces --set-gtid-purged=OFF \
      --max_allowed_packet=8M --net_buffer_length=1M axiom "$table" |
      sed -n "/^INSERT INTO \`$table\` /p" | gzip -n -1 > "$snapshot" || fail "dump failed"
    data_hash=$(gzip -dc "$snapshot" | sha256sum | cut -d' ' -f1)
    ddl_hash=$(sha256sum "$ddl" | cut -d' ' -f1)
    live=$(live_structure "$table")
    live_hash=$(printf %s "$live" | sha256sum | cut -d' ' -f1)
    saved=''
    if [[ -n ${DB_STATE:-} && -f $DB_STATE/$table ]]; then saved=$(cat "$DB_STATE/$table"); fi
    if [[ ${FULL:-0} == 0 && $live != missing && $saved == "$ddl_hash $live_hash $data_hash" ]]; then
      echo "schema and rows $table unchanged"
      rm -f "$snapshot"
      continue
    fi
    tables+=("$table")
    remote_query "CREATE TABLE $stage (
$sql"
    owned+=("$stage")
    canonical=$(structure "$stage")
    [[ $canonical == 'CREATE TABLE ('* ]] || fail "cannot inspect staged definition"
    schemas[$table]=$canonical
    if [[ -n ${DB_STATE:-} && $DRY == 0 ]]; then
      schema_hash=$(printf %s "$canonical" | sha256sum | cut -d' ' -f1)
      echo "$ddl_hash $schema_hash $data_hash" > "$DB_STATE/$table.next"
    fi
    echo "plan refresh $table"
    before[$table]=$live
    if [[ $live == "$canonical" ]]; then
      echo "schema $table unchanged"
    elif [[ $live == missing ]]; then
      echo "schema $table missing; would create"
    else
      echo "schema $table changed; backup ${table}_backup_$run"
      diff -u --label live --label canonical <(echo "$live") <(echo "$canonical") || [[ $? == 1 ]]
    fi
    guard_live
    canonical=$(remote_query "$(columns "$stage")")
    if [[ $live != missing ]]; then
      live=$(remote_query "$(columns "$table")")
      check_columns live "$live" "$canonical"
    fi
    local_rows=$(local_mysql -e "$(columns "$table")")
    check_columns local "$local_rows" "$canonical"
    counts[$table]=$(local_mysql -e "SELECT COUNT(*) FROM $table")
    [[ ${counts[$table]} =~ ^[0-9]+$ ]] || fail "invalid local count"
    if [[ ${before[$table]} != missing && ${counts[$table]} == 0 ]]; then
      nonempty=$(remote_query "SELECT EXISTS(SELECT 1 FROM $table)")
      [[ $nonempty == 0 ]] || fail "refusing to empty a populated table"
    fi
  done
  if (( !${#tables[@]} )); then echo "database unchanged"; exit 0; fi
  if (( DRY )); then echo 'dry run: no data loaded or live tables changed'; exit 0; fi

  for table in "${tables[@]}"; do
    stage=${stages[$table]}
    echo "loading $table into $stage"
    # Only send INSERT rows. In particular do not let dump SQL_MODE disable
    # strict checks or let an unexpected statement write to the live table.
    output=$(
      {
        echo "SET SESSION sql_mode='STRICT_ALL_TABLES,NO_AUTO_VALUE_ON_ZERO,NO_ENGINE_SUBSTITUTION';"
        gzip -dc "$work/$table.sql.gz" | sed "s/^INSERT INTO \`$table\` /INSERT INTO \`$stage\` /"
      } | remote_mysql
    ) || fail "dump or staging load failed"
    [[ -z $output ]] || fail "MySQL reported warnings during staging"
    staged=$(remote_query "SELECT COUNT(*) FROM $stage")
    [[ $staged == "${counts[$table]}" ]] || fail "staged count $staged differs from local ${counts[$table]}"
  done
  # No live table changes until every load and precondition has succeeded.
  for table in "${tables[@]}"; do
    stage=${stages[$table]}
    guard_live
    live=$(live_structure "$table")
    [[ $live == "${before[$table]}" ]] || fail 'live structure changed during staging'
    canonical=$(structure "$stage")
    [[ $canonical == "${schemas[$table]}" ]] || fail 'stage structure changed during load'
    if [[ $live != missing ]]; then
      if [[ $live == "$canonical" ]]; then
        old=${table}_old_$run
        obsolete+=("$old")
      else
        old=${table}_backup_$run
      fi
      swaps+=("$table TO $old")
    fi
    swaps+=("$stage TO $table")
  done
  sql=$(IFS=,; echo "${swaps[*]}")
  # Invalidate before the swap. A lost SSH acknowledgement must force
  # revalidation, even if the local dump subsequently reverts.
  if [[ -n ${DB_STATE:-} ]]; then
    for table in "${tables[@]}"; do rm -f "$DB_STATE/$table"; done
  fi
  remote_query "RENAME TABLE $sql"
  owned=()
  if [[ -n ${DB_STATE:-} ]]; then
    for table in "${tables[@]}"; do mv "$DB_STATE/$table.next" "$DB_STATE/$table"; done
  fi
  echo "atomic schema and data swap complete"
  for old in "${obsolete[@]}"; do
    remote_query "DROP TABLE $old" || echo "Cleanup pending: $old" >&2
  done
)

