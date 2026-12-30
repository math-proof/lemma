#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
src=${APTED_SOURCE:-/mnt/e/github/tree-similarity}/src
out=$PWD/tmp/apted-build
mkdir -p "$out"
test -r "$src/ted/apted_tree_index.h"
inc=$(node -p 'require("path").resolve(process.execPath, "../../include/node")')
test -r "$inc/node_api.h"
npm install --prefix "$out" --no-fund --no-audit --ignore-scripts node-addon-api@8.5.0
flags=()
libs=()
if command -v "${CXX:-g++}" >/dev/null; then
  compiler=${CXX:-g++}
else
  # Minimal Ubuntu 22.04 WSL: use Lean's Clang with local Ubuntu headers.
  compiler=$HOME/.elan/toolchains/$(tr : - < lean-toolchain | sed 's/\//--/;s/lean4-/lean4---/')/bin/clang
  test -x "$compiler"
  sys=$out/sysroot/usr/include
  if [[ ! -d "$sys/c++/11" ]]; then
    (cd "$out"
     apt-get download libstdc++-11-dev libc6-dev linux-libc-dev
     for deb in libstdc++-11-dev_*.deb libc6-dev_*.deb linux-libc-dev_*.deb; do
       dpkg-deb -x "$deb" sysroot
     done)
  fi
  flags=(-fuse-ld=lld -nostdlib -isystem "$(dirname "$compiler")/../include/clang" -isystem "$sys/c++/11" -isystem "$sys/x86_64-linux-gnu/c++/11" -isystem "$sys/x86_64-linux-gnu" -isystem "$sys")
  libs=(-L/usr/lib/x86_64-linux-gnu -l:libstdc++.so.6 -l:libgcc_s.so.1 -l:libm.so.6 -l:libc.so.6)
fi
"$compiler" -std=c++17 -O2 -fPIC -shared -pthread "${flags[@]}" -I"$inc" \
  -I"$out/node_modules/node-addon-api" -I"$src" server/apted/addon.cpp "${libs[@]}" -o "$out/apted.node.new"
mv "$out/apted.node.new" "$out/apted.node"
