#!/bin/sh
# Lean budget status and v1 boot initializer. For either backend run:
#   bash scripts/installLeanBudget.sh
#   /usr/local/sbin/lean-budget-init --status     # read-only, no sudo needed
# Existing /etc/wsl.conf hook runs the installed copy on each WSL startup:
#   [boot]
#   command=/usr/local/sbin/lean-budget-init
# Requires the memory controller with swap accounting. The combined limit covers
# RAM plus swap together. It does not reserve swap or change host settings.
set -eu
PATH=/usr/sbin:/usr/bin:/sbin:/bin
controller=/sys/fs/cgroup/memory
group=$controller/lean-build
paused=/run/lean-budget/paused
# The installer pins the invoking user's numeric UID for root-only boot runs.
owner_uid=${SUDO_UID:-}
gib=1073741824
ram_gib=${LEAN_RAM_GIB-22}
combined_gib=${LEAN_COMBINED_GIB-32}
reserve_gib=${LEAN_RESERVE_GIB-4}
mem=$group/memory.limit_in_bytes
memsw=$group/memory.memsw.limit_in_bytes
usage=$group/memory.memsw.usage_in_bytes
procs=$group/cgroup.procs

die() {
    printf 'lean-budget-init: %s\n' "$*" >&2
    exit 1
}

for value in "$ram_gib" "$combined_gib" "$reserve_gib"; do
    case "$value" in ''|*[!0-9]*|0?*|????????*) die "expected whole GiB values (0 to 9999999), got '$value'" ;; esac
done
[ "$ram_gib" -gt 0 ] && [ "$combined_gib" -ge "$ram_gib" ] ||
    die "combined GiB must be at least RAM GiB, and RAM must be positive"
[ "$reserve_gib" -lt "$combined_gib" ] || die "reserve must be smaller than combined GiB"
ram=$((ram_gib * gib))
combined=$((combined_gib * gib))
reserve=$((reserve_gib * gib))

case "$#:${1-}" in
    1:--config) printf '%s %s %s\n' "$ram_gib" "$combined_gib" "$reserve_gib"; exit 0 ;;
    0:) ;;
    1:--status)
        current=$group/memory.usage_in_bytes
        if [ -f /sys/fs/cgroup/cgroup.controllers ] &&
           slice=$(systemctl --user show --property=ControlGroup --value leanbuild.slice 2>/dev/null) &&
           [ -n "$slice" ] && [ -f "/sys/fs/cgroup$slice/memory.max" ]; then
            group=/sys/fs/cgroup$slice
            mem=$group/memory.max
            current=$group/memory.current
            memsw=$group/memory.swap.max
            usage=$group/memory.swap.current
            procs=$group/cgroup.procs
        fi
        for file in "$mem" "$current" "$memsw" "$usage"; do
            value=$(cat "$file") || die "cannot read $file"
            if [ "$value" = max ]; then printf '%s = max\n' "${file##*/}"; continue; fi
            formatted=$(LC_ALL=C awk -v bytes="$value" -v gib="$gib" 'BEGIN { printf "%.2f", bytes / gib }')
            printf '%s = %s GiB (%s bytes)\n' "${file##*/}" "$formatted" "$value"
        done
        count=$(find "$group" -name cgroup.procs -exec cat {} + | wc -l)
        printf 'processes = %s\n' "$count"
        exit 0 ;;
    *) die "usage: $0 [--status|--config]" ;;
esac

[ "$(id -u)" = 0 ] || die "run as root to apply limits, or use --status"
[ -f "$controller/memory.limit_in_bytes" ] || die "missing cgroup v1 memory controller"
case "$owner_uid" in ''|0|*[!0-9]*) die "install with scripts/installLeanBudget.sh as a regular user" ;; esac
id -nu "$owner_uid" >/dev/null || die "UID $owner_uid does not exist"
mkdir -p "$group"
[ -f "$memsw" ] && [ -f "$usage" ] || die "memory+swap accounting unavailable"

old_ram=$(cat "$mem")
old_combined=$(cat "$memsw")
case "$old_combined" in ''|*[!0-9]*) die "invalid memory+swap limit" ;; esac
if [ "$old_ram" != "$ram" ]; then
    jobs=$(cat "$procs")
    [ -z "$jobs" ] || die "cannot change RAM limit with active jobs"
    # cgroup v1 requires the RAM limit to stay at or below the combined cap.
    if [ "$old_combined" -lt "$ram" ]; then
        printf '%s\n' "$combined" > "$memsw"
        old_combined=$(cat "$memsw")
        [ "$old_combined" = "$combined" ] || die "memory+swap limit readback failed"
    fi
    printf '%s\n' "$ram" > "$mem"
fi
[ "$(cat "$mem")" = "$ram" ] || die "RAM limit readback failed"

if [ "$old_combined" != "$combined" ]; then
    # Only tightening can trigger reclaim. Leave the reserve for allocation bursts
    # between the usage snapshot and the kernel applying the new limit.
    if [ "$old_combined" -gt "$combined" ]; then
        used=$(cat "$usage")
        [ "$used" -le "$((combined - reserve))" ] ||
            die "memory+swap usage $used bytes exceeds $((combined_gib - reserve_gib)) GiB, retry after usage falls"
    fi
    printf '%s\n' "$combined" > "$memsw"
fi
[ "$(cat "$memsw")" = "$combined" ] || die "memory+swap limit readback failed"

mkdir -p /run/lean-budget
printf '%s\n' "$ram" > /run/lean-budget/ram-limit.new
mv /run/lean-budget/ram-limit.new /run/lean-budget/ram-limit
touch "$paused"
chown "$owner_uid" "$procs" "$paused"
