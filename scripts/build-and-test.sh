#!/usr/bin/env bash
set -euo pipefail

# The Rust LiteSVM runner does not depend on the Lean build. Compile it (release bin + test harness,
# one shared dependency build) in the background while Lake runs; the Lake tail is serial, so cores idle.
CARGO_LOG="$(mktemp)"
( cargo build --manifest-path svm-runner/Cargo.toml --release \
  && cargo test --manifest-path svm-runner/Cargo.toml --release --no-run ) >"${CARGO_LOG}" 2>&1 &
CARGO_PID=$!
trap 'kill "${CARGO_PID}" 2>/dev/null || true; rm -f "${CARGO_LOG}"' EXIT

echo "=== 0. Check for orphaned Lean modules & certified artifact index ==="
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py

echo "=== 1. Build the typed core, companion programs, and companion proofs ==="
lake build Percolator Percolator.Core.Dispatch Percolator.Matcher Percolator.OracleAdapter \
  Percolator.RewardModule Percolator.InsuranceModule Percolator.PercolatorVault \
  Percolator.EvilMatcher Percolator.LimitMatcher Percolator.OracleAmmMatcher \
  Percolator.EwmaOracle Percolator.GovernanceModule Percolator.IncentivesModule \
  Examples.Noop Percolator.Verify.TypedCompanionFixes Percolator.Verify.TypedHygieneCheck \
  lean-svm:lean-svm

LEAN_SVM_DIR=".lake/packages/lean-svm"
LEAN_SVM_BIN="${LEAN_SVM_DIR}/.lake/build/bin/lean-svm"
LEAN_SVM_LIB="${LEAN_SVM_DIR}/.lake/build/lib/lean"
if [ ! -x "${LEAN_SVM_BIN}" ]; then
  echo "ERROR: pinned lean-svm compiler binary not found at ${LEAN_SVM_BIN}" >&2
  exit 1
fi

echo "=== 2. Compile and certify the typed core, 10 companion modules, and 2 LiteSVM fixtures (parallel) ==="
mkdir -p build
certify() { # args: the `lean-svm build MODULE ENTRY -o build/OUT.so --certify` words; one process per ELF
  local log="${5%.so}.log"
  LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" "${LEAN_SVM_BIN}" "$@" >"${log}" 2>&1
}
export -f certify
export LEAN_SVM_BIN LEAN_SVM_LIB
# One literal `build ... --certify` line per target: scripts/check_certified_artifacts.py reads them from this file.
CERTIFY_BUILDS="build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify
build Percolator.Matcher Percolator.Matcher.entrypoint -o build/matcher.so --certify
build Percolator.OracleAdapter Percolator.OracleAdapter.entrypoint -o build/oracle_adapter.so --certify
build Percolator.RewardModule Percolator.RewardModule.entrypoint -o build/reward_module.so --certify
build Percolator.InsuranceModule Percolator.InsuranceModule.entrypoint -o build/insurance_module.so --certify
build Percolator.PercolatorVault Percolator.PercolatorVault.entrypoint -o build/percolator_vault.so --certify
build Percolator.EvilMatcher Percolator.EvilMatcher.entrypoint -o build/evil_matcher.so --certify
build Percolator.LimitMatcher Percolator.LimitMatcher.entrypoint -o build/limit_matcher.so --certify
build Percolator.OracleAmmMatcher Percolator.OracleAmmMatcher.entrypoint -o build/oracle_amm_matcher.so --certify
build Percolator.EwmaOracle Percolator.EwmaOracle.entrypoint -o build/ewma_oracle.so --certify
build Percolator.GovernanceModule Percolator.GovernanceModule.entrypoint -o build/governance_module.so --certify
build Percolator.IncentivesModule Percolator.IncentivesModule.entrypoint -o build/incentives_module.so --certify
build Examples.Noop Examples.Noop.entrypoint -o build/noop.so --certify"
certify_rc=0
printf '%s\n' "${CERTIFY_BUILDS}" | xargs -P "${CERTIFY_JOBS:-4}" -L1 bash -c 'certify "$@"' _ || certify_rc=$?
printf '%s\n' "${CERTIFY_BUILDS}" | while read -r _ _ _ _ out _; do cat "${out%.so}.log"; done
[ "${certify_rc}" = 0 ] || { echo "ERROR: a --certify build failed (see build/*.log)" >&2; exit 1; }

echo "=== 2b. Verify compiled ELF sizes and SHA-256 digests against TypedCertifiedIndex ==="
python3 -B scripts/check_certified_artifacts.py --check-build-dir build

wait "${CARGO_PID}" || { cat "${CARGO_LOG}" >&2; echo "ERROR: svm-runner prebuild failed" >&2; exit 1; }

echo "=== 3. Execute all 17 LiteSVM verification, exchange, 8-leg CU stress, reward buy-and-burn, insurance module, adversarial matcher, flip, PercolatorVault/AMM, EwmaOracle & fuzz suites (sBPF v3 / Agave 4.x) ==="
cargo run --manifest-path svm-runner/Cargo.toml --release -- \
  build/percolator.so build/matcher.so build/oracle_adapter.so build/reward_module.so build/evil_matcher.so build/percolator_vault.so build/limit_matcher.so build/oracle_amm_matcher.so build/ewma_oracle.so build/insurance_module.so

echo "=== 4. Execute standalone Rust/LiteSVM release tests (cargo test --release) ==="
cargo test --manifest-path svm-runner/Cargo.toml --release
