#!/usr/bin/env bash
# Launch a single shared local OCR worker for all development website instances.
set -euo pipefail
cd "$(dirname "$0")/../.."
dir="$PWD/tmp/ocr-release"
if [[ ! -s $dir/int8/decoder.bin || ! -d $dir/node_modules/onnxruntime-node ]]; then
  bash scripts/ocr/stage.sh
fi
cp scripts/ocr/serve.mjs "$dir/"
pm="$PWD/node_modules/.bin/pm2"
export OCR_PORT=18766
if "$pm" describe lemma-ocr-local >/dev/null 2>&1; then
  "$pm" restart lemma-ocr-local --update-env
else
  "$pm" start "$dir/serve.mjs" --cwd "$dir" --name lemma-ocr-local --max-restarts 3
fi
curl -fsS --retry 6 --retry-connrefused --retry-delay 1 http://127.0.0.1:18766/health
"$pm" save
