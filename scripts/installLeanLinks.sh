#!/bin/bash
# Install repository entry points without leaving a gap in Elan's bin directory.
set -euo pipefail
root=$(dirname -- "$(dirname -- "$(realpath -- "${BASH_SOURCE[0]}")")")
cd "$root"
elan=${ELAN_HOME:-$HOME/.elan}/bin/elan
[[ -x $elan ]] || elan=$(command -v elan)
bin=$(dirname -- "$("$elan" which lake)")
[[ $("$elan" which lean) == "$bin/lean" ]] || { echo "Inconsistent Elan toolchain paths" >&2; exit 1; }
echo "Installing Lean links for $(id -un) (UID $(id -u)) in $bin"
# To refresh existing entry points, supply an exact copy of the prior template.
previous=${1:-scripts/lean-budget.sh}
bash -n scripts/lean-budget.sh
die() { echo "$*" >&2; exit 1; }
for tool in lake lean; do
  original=$bin/$tool.budget-original
  [[ -x $bin/$tool ]] || die "Missing executable $bin/$tool"
  if [[ -e $original || -L $original ]]; then
    [[ ! -L $original && -f $original && -x $original && $(head -c 4 "$original") == $'\x7fELF' ]] ||
      die "Invalid backup $original"
  fi
  if [[ -L $bin/$tool ]]; then
    [[ $(readlink "$bin/$tool") == "$root/$tool" && -x $original ]] ||
      die "Unexpected symlink or missing original for $bin/$tool"
  elif [[ -e $original ]]; then
    cmp -s "$bin/$tool" "$original" || cmp -s "$bin/$tool" scripts/lean-budget.sh ||
      die "Refusing to replace a different executable with an existing backup: $bin/$tool"
  elif [[ $(head -c 4 "$bin/$tool") != $'\x7fELF' ]]; then
    die "Expected an original ELF executable at $bin/$tool"
  fi
  if [[ -e $tool || -L $tool ]]; then
    test ! -L "$tool"
    cmp -s "$tool" scripts/lean-budget.sh || cmp "$tool" "$previous"
  fi
done
for tool in lake lean; do
  if ! cmp -s "$tool" scripts/lean-budget.sh; then
    mkdir -p "$root/tmp"
    temp=$(mktemp "$root/tmp/$tool.XXXXXXXX")
    install -m 755 scripts/lean-budget.sh "$temp"
    if [[ -e $tool ]]; then
      cmp "$tool" "$previous"
      mv -T "$temp" "$root/$tool"
    else
      mv -nT "$temp" "$root/$tool"
    fi
  fi
  cmp scripts/lean-budget.sh "$root/$tool"
  [[ -x $root/$tool ]] || chmod u+x "$root/$tool"
  if [[ ! -L $bin/$tool ]]; then
    # A hard link saves the exact original without an interval of unavailability.
    if [[ ! -e $bin/$tool.budget-original ]]; then
      ln "$bin/$tool" "$bin/$tool.budget-original"
    fi
    ln -s "$root/$tool" "$bin/$tool.link.$$"
    mv -T "$bin/$tool.link.$$" "$bin/$tool"
  fi
  ls -l "$bin/$tool"
done
