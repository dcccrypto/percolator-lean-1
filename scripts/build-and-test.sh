#!/usr/bin/env bash
set -euo pipefail

echo "=== 0. Check for orphaned Lean modules and the lean-svm pin ==="
python3 -B scripts/check_orphans.py
python3 -B scripts/check_lines.py
# build/ may still hold the previous round's files here; step 2b checks the new ones.
python3 -B scripts/check_certified_artifacts.py --no-build-dir

echo "=== 1. Build the typed core, companion programs, and companion proofs ==="
lake build Percolator Percolator.Core.Program Percolator.PropAmm Percolator.OracleAdapter \
  Percolator.RewardModule Percolator.BufferPoolsModule \
  Percolator.TestMatcher Percolator.LimitBook \
  Percolator.EwmaOracle Percolator.GovernanceModule Percolator.IncentivesModule \
  Examples.Noop
# the axioms of every declaration of every module, and a proof for every sentence of the pages
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean
lake build lean-svm:lean-svm

LEAN_SVM_DIR=".lake/packages/lean-svm"
LEAN_SVM_BIN="${LEAN_SVM_DIR}/.lake/build/bin/lean-svm"
LEAN_SVM_LIB="${LEAN_SVM_DIR}/.lake/build/lib/lean"
if [ ! -x "${LEAN_SVM_BIN}" ]; then
  echo "ERROR: pinned lean-svm compiler binary not found at ${LEAN_SVM_BIN}" >&2
  exit 1
fi

echo "=== 2. Compile and certify the typed core, 8 companion modules, and 2 LiteSVM fixtures ==="
CERTIFY_JOBS="${CERTIFY_JOBS:-4}"
CERTIFY_LOG_DIR="build/certify-logs"
rm -rf "${CERTIFY_LOG_DIR}"
mkdir -p build "${CERTIFY_LOG_DIR}"

LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  LEAN_SVM_BIN="${LEAN_SVM_BIN}" \
  CERTIFY_LOG_DIR="${CERTIFY_LOG_DIR}" \
  xargs -P "${CERTIFY_JOBS}" -L 1 bash -euo pipefail -c '
    out="$5"
    log="${CERTIFY_LOG_DIR}/$(basename "${out}" .so).log"
    if ! "${LEAN_SVM_BIN}" "$@" >"${log}" 2>&1; then
      echo "ERROR: --certify failed for $2 (${out}); log follows:" >&2
      cat "${log}" >&2
      exit 1
    fi
    echo "[certify] OK ${out}"
    cat "${log}"
  ' _ <<'EOF'
build Percolator.Core.Program Percolator.Core.program -o build/percolator.so --certify
build Percolator.PropAmm Percolator.PropAmm.entry -o build/propamm.so --certify
build Percolator.OracleAdapter Percolator.Oracle.Adapter.dispatch -o build/oracle_adapter.so --certify
build Percolator.RewardModule Percolator.Reward.Handlers.dispatch -o build/reward_module.so --certify
build Percolator.BufferPoolsModule Percolator.BufferPoolsModule.dispatch -o build/buffer_pools.so --certify
build Percolator.TestMatcher Percolator.TestMatcher.entry -o build/test_matcher.so --certify --require-read-bounds
build Percolator.LimitBook Percolator.LimitBook.entry -o build/limit_book.so --certify
build Percolator.EwmaOracle Percolator.EwmaOracle.dispatch -o build/ewma_oracle.so --certify
build Percolator.GovernanceModule Percolator.GovernanceModule.dispatch -o build/governance_module.so --certify
build Percolator.IncentivesModule Percolator.Incentives.entry -o build/incentives_module.so --certify
build Examples.Noop Examples.Noop.entrypoint -o build/noop.so --certify
EOF

echo "=== 2b. Verify compiled ELF sizes and SHA-256 digests against programs.json ==="
python3 -B scripts/check_certified_artifacts.py --check-build-dir build

echo "=== 3. Stories on the real virtual machine (LiteSVM) ==="
cargo test --manifest-path svm-runner/Cargo.toml --release
