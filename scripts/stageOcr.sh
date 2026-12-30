#!/usr/bin/env bash
# Stage only the trusted offline model runtime, never the download cache.
set -euo pipefail
cd "$(dirname "$0")/.."
src=${1:-tmp/ocr-release}
dest=assets/ocr
git check-ignore -q assets || { echo "assets must be gitignored" >&2; exit 1; }
[[ ! -L $dest && ! -L $dest/int8 ]] || exit 1
mapfile -t files < scripts/ocrRuntime.txt
for f in "${files[@]}"; do
  [[ -s $src/$f ]] || { echo "Missing runtime file $f" >&2; exit 1; }
done
mkdir -p "$dest"
if [[ $(realpath "$src/int8") == "$(realpath -m "$dest/int8")" ]]; then
  for f in "${files[@]}"; do cmp "$src/$f" "$dest/$f"; done
  echo "OCR runtime already staged"; exit 0
fi
printf '%s\n' "${files[@]}" | rsync -t --checksum --files-from=- "$src/" "$dest/"
for f in "${files[@]}"; do cmp "$src/$f" "$dest/$f"; done
echo "Verified ${#files[@]} model files in $dest"
