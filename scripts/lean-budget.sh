#!/bin/bash
# Elan invokes the toolchain symlink. Direct repository entry points and
# callers using realpath must also find the original in the toolchain.
set -eu
binary=${BASH_SOURCE[0]}
root=$(dirname -- "$(realpath -- "$binary")")
if [[ ! -x $binary.budget-original ]]; then
  binary=$(cd "$root" && "${ELAN_HOME:-$HOME/.elan}/bin/elan" which "${binary##*/}")
fi
original=$binary.budget-original
workdir=$(pwd -P)
if [[ ! -O $original || ! ( $workdir == "$root" || $workdir == "$root/"* ) ]]; then
  exec -a "$binary" "$original" "$@"
fi
inherited=false
while IFS=: read -r id controller group; do
  if [[ $controller == memory && $group == /lean-build ]]; then
    inherited=true
    break
  fi
done < /proc/self/cgroup
# Launch only after Bash restores the caller's stdin.
if "$inherited"; then
  exec -a "$binary" "$original" "$@"
fi
exec node "$root/scripts/buildGuard.js" --tool "$binary" "$@"
