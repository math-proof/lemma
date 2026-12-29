#!/usr/bin/env bash
# Run as the developer, including on subsequent toolchain upgrades.
# Use --check for read-only diagnostics without installing or invoking sudo.
set -euo pipefail
cd "$(dirname -- "$(realpath -- "${BASH_SOURCE[0]}")")/.."
case "$#:${1-}" in
  0:|1:--check) ;;
  *) echo "Usage: bash scripts/installLeanBudget.sh [--check]" >&2; exit 1 ;;
esac
v2root=/sys/fs/cgroup
controllers=
if [[ -r $v2root/cgroup.controllers ]]; then
  controllers=$(cat "$v2root/cgroup.controllers")
fi
printf 'PID 1: %s\nCgroup filesystem: %s\nV2 controllers: %s\n' \
  "$(cat /proc/1/comm)" "$(stat -fc %T "$v2root" 2>/dev/null || echo unavailable)" \
  "${controllers:-none at $v2root}"
if [[ ${1-} == --check ]]; then
  if [[ -f $v2root/memory/lean-build/memory.limit_in_bytes ]] ||
     { [[ -n $controllers ]] && systemctl --user is-active --quiet leanbuild.slice 2>/dev/null; }; then
    sh scripts/cgroup.sh --status
  else
    echo "No active Lean memory budget detected."
  fi
  exit 0
fi
uid=$(id -u)
config=$(sh scripts/cgroup.sh --config)
read -r ram combined reserve <<< "$config"
[[ $uid != 0 ]] || { echo "Run the installer without sudo" >&2; exit 1; }
controller=/sys/fs/cgroup/memory
init=/usr/local/sbin/lean-budget-init
version=${LEAN_CGROUP_VERSION:-auto}
case "$version" in auto|v1|v2) ;; *) echo "Expected LEAN_CGROUP_VERSION=auto, v1 or v2" >&2; exit 1 ;; esac
if [[ $version != v1 && " $controllers " == *" memory "* ]] &&
   command -v systemd-run >/dev/null && command -v systemctl >/dev/null &&
   manager=$(systemctl --user show --property=ControlGroup --value -- -.slice 2>/dev/null) &&
   [[ $manager == /* && -f $v2root$manager/memory.swap.max ]] &&
   grep -qw memory "$v2root$manager/cgroup.controllers"; then
  # The user manager owns the hierarchy and moves each job into a scope.
  # Limits on their common parent apply to the sum of all Lean jobs.
  unit=leanbuild.slice
  dir=${XDG_CONFIG_HOME:-$HOME/.config}/systemd/user
  file=$dir/$unit
  marker='# Managed by scripts/installLeanBudget.sh'
  if [[ -L $file || ( -e $file && $(head -n1 "$file") != "$marker" ) ]]; then
    echo "Refusing to overwrite unmanaged $file" >&2
    exit 1
  fi
  swap=$((combined - ram))
  group=$v2root$manager/$unit
  mkdir -p "$dir"
  temp=$(mktemp "$dir/.leanbuild.XXXXXXXX")
  trap 'rm -f "$temp"' EXIT
  cat > "$temp" <<EOF
$marker
[Unit]
Description=Lean compilation budget
[Slice]
MemoryAccounting=yes
MemoryMax=${ram}G
MemorySwapMax=${swap}G
[Install]
WantedBy=default.target
EOF
  if ! cmp -s "$temp" "$file"; then
    if [[ -f $group/cgroup.events ]] && grep -qx 'populated 1' "$group/cgroup.events"; then
      echo "Wait for active builds before changing the v2 budget" >&2
      exit 1
    fi
    mv -T "$temp" "$file"
  fi
  systemctl --user daemon-reload
  systemctl --user enable --now "$unit"
  if [[ $(cat "$group/memory.max") != "$((ram * 1073741824))" ||
        $(cat "$group/memory.swap.max") != "$((swap * 1073741824))" ]]; then
    echo "Unexpected memory limits on $group" >&2
    exit 1
  fi
  echo "cgroup v2: $group ($ram GiB RAM, $swap GiB swap)"
  sh scripts/cgroup.sh --status
  exit 0
fi
if [[ $version == v2 ]]; then
  echo "cgroup v2 requires a systemd user manager with delegated memory and swap accounting" >&2
  exit 1
fi
if [[ ! -f $controller/memory.limit_in_bytes || ! -f $controller/memory.memsw.limit_in_bytes ]]; then
  if [[ $version == v1 ]]; then echo "cgroup v1 memory+swap unavailable" >&2; exit 1; fi
  echo "Warning: neither supported memory controller is available. Only build locks and thread limits will apply." >&2
  exit 0
fi
echo "Using cgroup v1 memory+swap accounting"
for file in "$controller/lean-build/cgroup.procs" /run/lean-budget/paused; do
  if [[ -e $file && ! -O $file && $(stat -c %u "$file") != 0 ]]; then
    echo "Refusing to take over the Lean budget from another user ($file)" >&2
    exit 1
  fi
done
mkdir -p tmp
dir=$(mktemp -d tmp/budget-install.XXXXXXXX)
trap 'rm -rf "$dir"' EXIT
sed -e "s/^owner_uid=.*/owner_uid=$uid/" \
    -e "s/^ram_gib=.*/ram_gib=$ram/" \
    -e "s/^combined_gib=.*/combined_gib=$combined/" \
    -e "s/^reserve_gib=.*/reserve_gib=$reserve/" scripts/cgroup.sh > "$dir/init"
sh -n "$dir/init"
if ! cmp -s "$dir/init" "$init" || [[ ! -x $init || $(stat -c %u "$init") != 0 ]]; then
  sudo install -o root -g root -m 0755 "$dir/init" "$init"
fi
sudo "$init"
"$init" --status

# Preserve an existing WSL boot command. Never copy a user's project path
# into a command executed as root.
if grep -qi microsoft /proc/sys/kernel/osrelease; then
  conf=/etc/wsl.conf
  input=/dev/null
  if [[ -f $conf ]]; then input=$conf; fi
  if awk -f scripts/leanBoot.awk "$input" > "$dir/wsl.conf"; then
    if ! cmp -s "$input" "$dir/wsl.conf"; then
      sudo install -o root -g root -m 0644 "$dir/wsl.conf" "$conf"
    fi
  else
    echo "WSL boot command already configured. Add $init to it to restore limits after restart." >&2
  fi
else
  echo "For persistence on non-WSL Linux, run $init at boot as root."
fi
