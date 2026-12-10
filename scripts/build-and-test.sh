#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Build the typed core, companion programs, and companion proofs ==="
lake build Percolator.Core.Dispatch Percolator.Matcher Percolator.OracleAdapter \
  Percolator.RewardModule Percolator.InsuranceModule Percolator.PercolatorVault \
  Percolator.EvilMatcher Percolator.LimitMatcher Percolator.OracleAmmMatcher \
  Percolator.EwmaOracle Examples.Noop \
  Percolator.Verify.TypedCompanionFixes Percolator.Verify.TypedHygieneCheck
lake build lean-svm:lean-svm

LEAN_SVM_DIR=".lake/packages/lean-svm"
LEAN_SVM_BIN="${LEAN_SVM_DIR}/.lake/build/bin/lean-svm"
LEAN_SVM_LIB="${LEAN_SVM_DIR}/.lake/build/lib/lean"
if [ ! -x "${LEAN_SVM_BIN}" ]; then
  echo "ERROR: pinned lean-svm compiler binary not found at ${LEAN_SVM_BIN}" >&2
  exit 1
fi

echo "=== 2. Compile and certify the typed core, 8 companion modules, and 2 LiteSVM fixtures ==="
mkdir -p build
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.Matcher Percolator.Matcher.entrypoint -o build/matcher.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.OracleAdapter Percolator.OracleAdapter.entrypoint -o build/oracle_adapter.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.RewardModule Percolator.RewardModule.entrypoint -o build/reward_module.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.InsuranceModule Percolator.InsuranceModule.entrypoint -o build/insurance_module.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.PercolatorVault Percolator.PercolatorVault.entrypoint -o build/percolator_vault.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.EvilMatcher Percolator.EvilMatcher.entrypoint -o build/evil_matcher.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.LimitMatcher Percolator.LimitMatcher.entrypoint -o build/limit_matcher.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.OracleAmmMatcher Percolator.OracleAmmMatcher.entrypoint -o build/oracle_amm_matcher.so --certify
LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Percolator.EwmaOracle Percolator.EwmaOracle.entrypoint -o build/ewma_oracle.so --certify

LEAN_PATH="${LEAN_SVM_LIB}:.lake/build/lib/lean" \
  "${LEAN_SVM_BIN}" build Examples.Noop Examples.Noop.entrypoint -o build/noop.so --certify

echo "=== 3. Execute all 18 LiteSVM verification, exchange, 8-leg CU stress, reward buy-and-burn, insurance module, adversarial matcher, flip, PercolatorVault/AMM, EwmaOracle & fuzz suites (sBPF v3 / Agave 4.x) ==="
cargo run --manifest-path svm-runner/Cargo.toml --release -- \
  build/percolator.so build/matcher.so build/oracle_adapter.so build/reward_module.so build/evil_matcher.so build/percolator_vault.so build/limit_matcher.so build/oracle_amm_matcher.so build/ewma_oracle.so build/insurance_module.so

echo "=== 4. Execute standalone Rust/LiteSVM release tests (cargo test --release) ==="
cargo test --manifest-path svm-runner/Cargo.toml --release
