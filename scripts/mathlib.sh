# usage: bash scripts/mathlib.sh

if [ ! -f "server/json/mathlib.jsonl" ]; then
  time LEAN_NUM_THREADS=2 lake build Mathlib
  # each lean process needs ~7GB RAM; keep parallel chunks low
  # JSONL is written by the Lean process (LEAN_MATHLIB_JSONL), one object per line.
  # Do not redirect stdout: lake warnings would land in the JSONL, and the
  # redirect buffer holds the whole chunk until the process exits.
  mkdir -p server/json
  chunks=${MATHLIB_CHUNKS:-2}
  for ((i = 0; i < chunks; i++)); do
    CHUNK_IDX=$i NUM_CHUNKS=$chunks \
      LEAN_MATHLIB_JSONL="server/json/mathlib.$i.jsonl" \
      LEAN_NUM_THREADS=2 lake env lean -j 2 Def/Lean/Meta/Mathlib.lean &
  done
  wait
  cat $(seq -f "server/json/mathlib.%g.jsonl" 0 $((chunks - 1))) > server/json/mathlib.jsonl
  rm -f $(seq -f "server/json/mathlib.%g.jsonl" 0 $((chunks - 1)))
fi

if [ ! -f "server/json/mathlib.tsv" ]; then
  jq -r '[.name, .type] | @tsv' server/json/mathlib.jsonl > server/json/mathlib.tsv
fi


MYSQL_PORT=${MYSQL_PORT:-3306}

mysql --local-infile=1 -p$MYSQL_PWD -P$MYSQL_PORT -D axiom < scripts/sql/insert/mathlib.sql 2>&1 | tee test.log
grep -P "ERROR \d+ \(\w+\) at line \d+: Table 'axiom.mathlib' doesn't exist" test.log
if [ $? -eq 0 ]; then
  mysql -p$MYSQL_PWD -P$MYSQL_PORT -D axiom < scripts/sql/create/mathlib.sql
  # Check if the mysql command was successful
  if [ $? -eq 0 ]; then
    echo "Table 'mathlib' created successfully."
    bash $0 $*
  else
    echo "Failed to create table 'mathlib'."
    exit 1
  fi
fi
