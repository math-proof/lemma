#!/bin/bash
# Installed beside the original Elan toolchain binaries. Never source repo
# code for other users or projects, or queue a child behind its own parent.
set -eu
root=/home/cosmos/github/lean
binary=${BASH_SOURCE[0]}
original=$binary.budget-original
if [[ $EUID != 1000 || ! ( $PWD == "$root" || $PWD == "$root/"* ) ]]; then
  exec -a "$binary" "$original" "$@"
fi
while IFS=: read -r id controller group; do
  if [[ $controller == memory && $group == /lean-build ]]; then
    exec -a "$binary" "$original" "$@"
  fi
done < /proc/self/cgroup
exec /usr/bin/node "$root/server/lean/buildGuard.js" --tool "$binary" "$@"
