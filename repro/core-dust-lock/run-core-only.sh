#!/bin/bash
# Core-only dust-lock repro on ELFs built from Toly's CURRENT main (gate: TypedCertified* pins at the checked SHA). No companion deployed.
# Adapted from ~/leanmig/companions/e2e/e2e-risk.sh (same surfpool 1.10.0 / agave 4.4.2 / Toly _ub-deploy runbook); own port/dirs.
set -uo pipefail
export REAL_HOME=$HOME; L=$REAL_HOME/leanmig/lanes/toly-dustlock-verify; LABEL=${1:-v1}
export RPC_PORT=${RPC_PORT:-19841} NETWORK=local
source $REAL_HOME/leanmig/e2e/env.sh
export BUILD_DIR=${BUILD_DIR:-$L/src/percolator-lean/build}; export WAIVE=${WAIVE:-}
export KEYS=$L/keys-$LABEL OUT=$L/evidence/out-$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_BUILD_DIR=$BUILD_DIR V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
LOG=$L/evidence/run-core-only-$LABEL.log; mkdir -p $L/evidence; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
cleanup() { pkill -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; true; }
fail() { say "FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || fail setup
for b in $SURF $AGAVE/solana $TSX; do [ -e "$b" ] || fail "missing $b"; done
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null
say "[1] ELF gate vs TypedCertified* pins at $(git -C $L/src/percolator-lean rev-parse --short HEAD)"
node $L/harness/gate-pins.mjs "$BUILD_DIR" $L/src/percolator-lean/Percolator/Verify $REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "ELF != current pins"
say "[2] simnet :$RPC_PORT"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $RPC_PORT -w $((RPC_PORT+1)) -k $HOME/.config/solana/id.json -f 5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"
say "[3] Toly deploy runbook"
cd $WT; $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?; say "    deploy rc $rc: $(tail -1 $OUT/01-deploy.txt)"
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "deploy"
say "[4] ${TEST:-core-dust-lock-e2e.ts}"
TEST=${TEST:-core-dust-lock-e2e.ts}; TN=$(basename $TEST .ts)
cd $L/harness; ln -sfn $REAL_HOME/leanmig/lanes/lean-risk-rootcause/e2e/node_modules node_modules 2>/dev/null
OUT_JSON=$OUT/$TN.json $TSX $TEST 2>&1 | tee $OUT/02-$TN.txt; rc=${PIPESTATUS[0]}
say "RESULT rc=$rc evidence $OUT"; exit $rc
