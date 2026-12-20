mkdir -p ../assets/data/test
for py in models/corpus/synthetic/*.py; do
  echo "generating test jsonl from $py:"
  python $py --mysql false
done
