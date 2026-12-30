# Sourced inside deploy_mysql. Compare the actual derived data, including
# re-renders and database-only edits between two identical Git snapshots.
deploy_lean_rows() {
  local -a related=(lemma docstring fingerprint inverted)
  local -A fields=(
    [lemma]='id,module,imports,header,declaration,lemma,meta,date'
    [docstring]='id,lemma_id,text'
    [fingerprint]='id,lemma_id,section,latex_id,fingerprint'
    [inverted]='name,id,lemma_id,section,latex_id,count'
  )
  local table cols query='' idlist n output
  local -A lists
  local -a ids
  for table in "${related[@]}"; do
    cols=${fields[$table]}
    query+="SELECT '$table',id,COUNT(*),HEX(BIT_XOR(UNHEX(SHA2(JSON_ARRAY($cols),256)))) FROM $table GROUP BY id;"
  done
  local snapshot="START TRANSACTION WITH CONSISTENT SNAPSHOT, READ ONLY; $query COMMIT;"
  local_mysql -e "$snapshot" > "$work/local.tsv"
  remote_query "$snapshot" > "$work/live.tsv"
  python3 - "$work" <<'PY'
import pathlib,re,sys
root=pathlib.Path(sys.argv[1])
def read(name):
    rows={}
    for line in (root/name).read_text().splitlines():
        if not re.fullmatch(r'(lemma|inverted|fingerprint|docstring)\t[0-9]+\t[1-9][0-9]*\t[A-F0-9]{64}',line):
            raise ValueError('Unexpected MySQL digest output')
        table,key,count,digest=line.split('\t')
        rows[table,int(key)]=(count,digest)
    if not all(any(t==table for t,k in rows) for table in ['lemma','inverted','fingerprint','docstring']):
        raise ValueError('Refusing an incomplete snapshot')
    return rows
local,live=read('local.tsv'),read('live.tsv')
changed={i for t,i in local.keys()|live.keys() if local.get((t,i))!=live.get((t,i))}
for t in ['lemma','docstring','fingerprint','inverted']:
    a={i for table,i in local if table==t}
    b={i for table,i in live if table==t}
    delta=sorted(i for i in a|b if local.get((t,i))!=live.get((t,i)))
    (root/(t+'.ids')).write_text(''.join(str(i)+'\n' for i in delta))
    print(t, 'added IDs',len(a-b),'removed IDs',len(b-a),'modified IDs',sum(local[t,i]!=live[t,i] for i in a&b))
(root/'ids').write_text(''.join(str(i)+'\n' for i in sorted(changed)))
PY
  mapfile -t ids < "$work/ids"
  n=${#ids[@]}
  echo "Lean database: $n changed IDs"
  (( n )) || return 0
  (( DRY )) && return 0
  for table in "${related[@]}"; do
    [[ -s $work/$table.ids ]] || continue
    idlist=$(paste -sd, "$work/$table.ids")
    (( ${#idlist} < 120000 )) || fail 'large refresh requires --db'
    lists[$table]=$idlist
    guard_live
    [[ $(live_structure "$table") != missing ]] || fail 'missing table'
    [[ $(local_mysql -e "$(columns "$table")") == "$(remote_query "$(columns "$table")")" ]] || fail 'column mismatch, check --db -n'
    env -u MYSQL_PWD mysqldump --defaults-extra-file="$work/client.cnf" \
      --single-transaction --no-create-info --complete-insert --skip-triggers \
      --skip-add-locks --skip-disable-keys --no-tablespaces --set-gtid-purged=OFF \
      --where="id IN ($idlist)" axiom "$table" |
      sed -n "/^INSERT INTO \`$table\` /p" | gzip -1 > "$work/$table.sql.gz"
  done
  # Check all four changed subsets before committing. A duplicate primary
  # key in the assertion table aborts the mysql batch and rolls back.
  {
    echo "SET SESSION sql_mode='STRICT_ALL_TABLES,NO_ZERO_DATE,NO_ZERO_IN_DATE,ERROR_FOR_DIVISION_BY_ZERO,NO_AUTO_VALUE_ON_ZERO,NO_ENGINE_SUBSTITUTION';"
    echo "CREATE TEMPORARY TABLE expected(t VARCHAR(12),id INT,n BIGINT,h CHAR(64),PRIMARY KEY(t,id));"
    echo "CREATE TEMPORARY TABLE assertion(ok INT PRIMARY KEY); INSERT INTO assertion VALUES(1);"
    echo "START TRANSACTION;"
    for table in "${related[@]}"; do
      [[ -n ${lists[$table]:-} ]] || continue
      idlist=${lists[$table]}
      echo "DELETE FROM $table WHERE id IN ($idlist);"
      gzip -dc "$work/$table.sql.gz"
      echo "DELETE FROM expected;"
      awk -v t="$table" 'NR==FNR{ids[$1]=1;next} $1==t && ($2 in ids){printf "INSERT INTO expected VALUES(\047%s\047,%s,%s,\047%s\047);\n",$1,$2,$3,$4}' "$work/$table.ids" "$work/local.tsv"
      cols=${fields[$table]}
      echo "INSERT INTO assertion SELECT 1 WHERE (SELECT COUNT(*) FROM $table WHERE id IN ($idlist)) <> (SELECT COALESCE(SUM(n),0) FROM expected);
        INSERT INTO assertion SELECT 1 WHERE EXISTS (SELECT 1 FROM (SELECT id, COUNT(*) n, HEX(BIT_XOR(UNHEX(SHA2(JSON_ARRAY($cols),256)))) h FROM $table WHERE id IN ($idlist) GROUP BY id) a LEFT JOIN expected e ON e.id=a.id WHERE e.id IS NULL OR e.n<>a.n OR e.h<>a.h);"
    done
    echo "COMMIT;"
  } > "$work/apply.sql"
  for table in "${related[@]}"; do rm -f "$DB_STATE/$table"; done
  output=$(remote_mysql < "$work/apply.sql") || fail 'transaction failed'
  [[ -z $output ]] || fail 'unexpected MySQL warnings; recheck with --lean -n'
  echo "Committed and verified $n changed IDs"
}
