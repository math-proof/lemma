#!/usr/bin/env bash
# Runs over SSH. OCR lives in lemma-node, with its own pinned native dependencies.
set -euo pipefail
cd "$HOME/github/lean"
case "$1" in
  preflight)
    if [[ -L assets && $(readlink assets) == ../assets ]]; then mkdir -p ../assets; fi
    [[ ! -L assets/ocr && ! -L assets/ocr/int8 ]]
    mkdir -p assets/ocr
    exit 0 ;;
  prepare) ;;
  *) exit 2 ;;
esac
dir=$PWD/assets/ocr
cd "$dir"
for f in baseline.json tokenizer{,_config}.json int8/{encoder,decoder}.{onnx,bin}; do
  [[ -s $f ]] || { echo "Missing OCR asset $f" >&2; exit 1; }
done
check_deps() {
  node <<'JS'
const lock = require('./package-lock.json').packages;
const installed = require('./node_modules/.package-lock.json').packages;
for (const [name, pkg] of Object.entries(lock)) {
  if (name && (installed[name]?.integrity !== pkg.integrity ||
               installed[name]?.version !== pkg.version)) process.exit(1);
}
for (const dep of ['pngjs','jpeg-js','@huggingface/tokenizers','onnxruntime-node']) require(dep);
JS
}
if ! check_deps 2>/dev/null; then
  npm ci --omit=dev --ignore-scripts --no-audit --no-fund
  check_deps
fi
envfile=/etc/lemma-node.env
if ! grep -Fxq "OCR_MODEL_DIR=$dir" "$envfile"; then
  touch "$envfile"
  chmod 600 "$envfile"
  sed -i '/^OCR_MODEL_DIR=/d' "$envfile"
  printf '\nOCR_MODEL_DIR=%s\n' "$dir" >> "$envfile"
fi
