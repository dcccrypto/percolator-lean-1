#!/usr/bin/env bash
set -u
SELF_DIR="$(cd "$(dirname "$0")" && pwd)"
REAL_LEAN="${SELF_DIR}/lean.real"

if [ -z "${LEAN_PROF_DIR:-}" ]; then
  exec "$REAL_LEAN" "$@"
fi

olean=""
src=""
prev=""
for a in "$@"; do
  if [ "$prev" = "-o" ]; then
    olean="$a"
    prev=""
    continue
  fi
  case "$a" in
    -o) prev="-o" ;;
    *.lean) src="$a" ;;
  esac
done

if [ -z "$olean" ] || [[ "$olean" != *.olean ]]; then
  exec "$REAL_LEAN" "$@"
fi

mod="$olean"
mod="${mod#*.lake/build/lib/lean/}"
mod="${mod%.olean}"
mod="${mod//\//.}"

mkdir -p "$LEAN_PROF_DIR"
tf=$(mktemp)
/usr/bin/time -f "%e\t%U\t%S\t%M" -o "$tf" "$REAL_LEAN" "$@"
rc=$?
vals=$(tail -n 1 "$tf" 2>/dev/null || echo "0\t0\t0\t0")
rm -f "$tf"
olen=0
if [ -f "$olean" ]; then
  olen=$(stat -c %s "$olean" 2>/dev/null || echo 0)
fi
printf "%s\t%s\t%d\t%s\t%s\n" "$mod" "$vals" "$rc" "$olen" "$src" > "${LEAN_PROF_DIR}/${mod}.tsv"
exit "$rc"
