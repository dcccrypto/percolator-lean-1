#!/usr/bin/env bash
# Independent Lean 4 kernel replay gate (`lean-svm#130`, `percolator-lean#247`/`#250`).
# For each target module, the full transitive `.olean` dependency closure is checked by a Lean 4 kernel:
# 1. `leanchecker --fresh` replays it into an empty environment. It takes one constant per name.
# 2. `scripts/check_copies.lean` (from `lean-svm`) gives the kernel the other proofs of a name that several
#    modules have, which step 1 never sees, and refuses an axiom under the name of a theorem (`lean-svm#289`).
# Both must pass: a proof forged with `debug.skipKernelTC` (via `set_option` or
# `run_cmd withOptions ... addDecl`) is rejected in either.
# The default target `Percolator` imports every module under `Percolator/` (`scripts/check_orphans.py`).
set -euo pipefail

if [ "$#" -eq 0 ]; then
  MODS=("Percolator")
else
  MODS=("$@")
fi

copies="$(dirname "$0")/check_copies.lean"
for mod in "${MODS[@]}"; do
  echo "=== leanchecker --fresh ${mod} ==="
  lake env leanchecker --fresh "${mod}"
  echo "=== check_copies ${mod} ==="
  lake env lean --run "${copies}" "${mod}"
done
echo "[KERNEL REPLAY PASSED] ${MODS[*]}"
