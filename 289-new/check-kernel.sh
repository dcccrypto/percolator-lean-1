#!/usr/bin/env bash
# Independent Lean 4 kernel replay gate (`lean-svm#130`).
# Replays the full transitive `.olean` dependency closure of each target module
# through a fresh Lean 4 kernel (`leanchecker --fresh`) so proofs forged with
# `debug.skipKernelTC` (via `set_option` or `run_cmd withOptions ... addDecl`)
# are unconditionally rejected.
set -euo pipefail

if [ "$#" -eq 0 ]; then
  MODS=("LeanSVM.Svm.CheckerDeclTest")
else
  MODS=("$@")
fi

if [ "${#MODS[@]}" -eq 1 ]; then
  echo "=== leanchecker --fresh ${MODS[0]} ==="
  lake env leanchecker --fresh "${MODS[0]}"
else
  # `--fresh` takes one module, and each run replays everything under it again (Init, Std, Lean and
  # the shared modules). One module that imports all the arguments replays their union once.
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  all="KernelReplayAll_$(od -An -N8 -tx1 /dev/urandom | tr -d ' \n')"
  IFS=: read -ra path <<<"$(lake env printenv LEAN_PATH):$(lake env lean --print-libdir)"
  for dir in "${path[@]}"; do
    if [ -e "$dir/$all" ] || [ -e "$dir/$all.olean" ]; then echo "$all exists in $dir" >&2; exit 1; fi
  done
  for mod in "${MODS[@]}"; do
    [[ $mod =~ ^[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*$ ]] || { echo "not a module name: $mod" >&2; exit 1; }
    echo "import $mod"
  done > "$tmp/$all.lean"
  lake env lean -R "$tmp" -o "$tmp/$all.olean" "$tmp/$all.lean"
  echo "=== leanchecker --fresh of ${MODS[*]} ==="
  # The replay takes one declaration per name: the second command checks the other proofs of a theorem name.
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker --fresh "$2" && lean --run "$3" "$2"' \
    sh "$tmp" "$all" "$(dirname "$0")/check_copies.lean"
fi
echo "[KERNEL REPLAY PASSED] ${MODS[*]}"
