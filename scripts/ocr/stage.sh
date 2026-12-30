#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
src=${OCR_ONNX_SOURCE:-/mnt/e/github/patch/tmp/moss_onnx}
dir=tmp/ocr-release
mkdir -p "$dir/int8"
cp scripts/ocr/{serve.mjs,benchmark.mjs,package*.json,lemma-ocr.service} patch/ocr/{index.html,example.jpg,LICENSE-example} "$dir/"
rsync -t "$src"/{case0.png,case1.png,case2.png,baseline.json,tokenizer.json,tokenizer_config.json} "$dir/"
rsync -t "$src"/int8/{encoder,decoder}.{onnx,bin} "$dir/int8/"
cd "$dir"
sed -i 's@image/png,image/jpeg,image/webp,image/bmp@image/png,image/jpeg@g;s@statusMsg(data.latex?@statusMsg(data.truncated?"Output truncated. Please crop the image.":data.latex?@' index.html
npm ci --prefix . --ignore-scripts --no-audit --no-fund --prefer-offline
LC_ALL=C sha256sum *.mjs *.json *.png *.jpg *.html *.service LICENSE-example int8/* > SHA256SUMS
