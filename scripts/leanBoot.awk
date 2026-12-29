BEGIN { hook = "command=/usr/local/sbin/lean-budget-init" }
/^[[:space:]]*\[/ {
  if (boot && !command) print hook
  boot = tolower($0) ~ /^[[:space:]]*\[boot\][[:space:]]*$/
  if (boot && seen++) exit 1
}
boot && tolower($0) ~ /^[[:space:]]*command[[:space:]]*=/ {
  line = $0
  gsub(/[[:space:]]/, "", line)
  if (line != hook) exit 1
  command = 1
}
{ print }
END {
  if (!seen) print "[boot]"
  if (!seen || (boot && !command)) print hook
}
