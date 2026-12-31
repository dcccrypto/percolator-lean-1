# Checks 92f60822. Run inside svm/.
MAIN=92f60822
reset() { git checkout -q -f --detach $MAIN && git clean -fdq; }
T() { cargo test --release --manifest-path svm-runner/Cargo.toml --test "$1" -- --nocapture 2>&1 | grep -E "^test |test result|differ|^error|panicked" | head -${2:-30}; }
reset

echo "### 280 lddw_second_slot"
git checkout -q fork/r1231/280-lddw-second-slot -- svm-runner/tests/lddw_second_slot.rs; T lddw_second_slot; reset

echo "### 281 model_gaps"
lake build Examples.ModelGaps 2>&1 | grep -E "^error|Build completed" | head -5; T model_gaps; reset

echo "### 287 live_regions"
git checkout -q fork/r1231/287-live-regions -- Examples/LiveRegions.lean svm-runner/tests/live_regions.rs
lake build Examples.LiveRegions 2>&1 | grep -E "^error|Build completed" | head -5; T live_regions; reset

echo "### 283 FlagJoin"
git checkout -q fork/r1231/283-flag-on-main -- Examples/FlagJoin.lean
lake env lean -Dlinter.unusedSimpArgs=false Examples/FlagJoin.lean > $OUT/flag-main.log 2>&1; echo "CHECK flag(main)=$?"; head -14 $OUT/flag-main.log; reset
