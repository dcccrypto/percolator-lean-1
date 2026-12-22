#!/usr/bin/env bash
# One A/B pair on one runner: cold `lake build` + gate checks + ELF build for BASE and PATCHED.
# usage: pair.sh REP BASE_SHA PATCHED_SHA OUT_DIR [VARIANT_NAME] [CERTIFY=1|0]
# Odd REP builds base first, even REP builds patched first (order swapped between repeats).
set -uo pipefail
rep=$1; base=$2; patched=$3; out=$4; variant=${5:-full}; certify=${6:-0}
root=$(pwd)
mkdir -p "$out"
tsv="$out/times.tsv"
echo -e "variant\trep\tside\torder\tphase\twall_s\tuser_s\tsys_s\tmaxrss_kb\trc" > "$tsv"

timeit() { # side order phase cmd...
  local side=$1 order=$2 phase=$3; shift 3
  local tf; tf=$(mktemp)
  /usr/bin/time -f "%e\t%U\t%S\t%M" -o "$tf" nice -n 10 "$@" >"$out/$side.$phase.log" 2>&1
  local rc=$?
  echo -e "$variant\t$rep\t$side\t$order\t$phase\t$(tail -n1 "$tf")\t$rc" >> "$tsv"
  return $rc
}

elf_phase() { # side order dir
  local side=$1 order=$2 dir=$3
  (
    cd "$dir"
    timeit "$side" "$order" lean_svm_bin lake build lean-svm:lean-svm || return 1
    local bin=".lake/packages/lean-svm/.lake/build/bin/lean-svm"
    local lib=".lake/packages/lean-svm/.lake/build/lib/lean"
    mkdir -p build
    export LEAN_PATH="${lib}:.lake/build/lib/lean"
    local flag=""
    if [ "$certify" = 1 ]; then flag="--certify"; fi
    while IFS='|' read -r mod entry outso; do
      local name; name=$(basename "$outso" .so)
      local phase_prefix="std_"
      if [ "$certify" = 1 ]; then phase_prefix="certify_"; fi
      timeit "$side" "$order" "${phase_prefix}${name}" "$bin" build "$mod" "$entry" -o "$outso" $flag
    done <<'LIST'
Percolator.Core.Dispatch|Percolator.Core.entrypoint|build/percolator.so
Percolator.Matcher|Percolator.Matcher.entrypoint|build/matcher.so
Percolator.OracleAdapter|Percolator.OracleAdapter.entrypoint|build/oracle_adapter.so
Percolator.RewardModule|Percolator.RewardModule.entrypoint|build/reward_module.so
Percolator.InsuranceModule|Percolator.InsuranceModule.entrypoint|build/insurance_module.so
Percolator.PercolatorVault|Percolator.PercolatorVault.entrypoint|build/percolator_vault.so
Percolator.EvilMatcher|Percolator.EvilMatcher.entrypoint|build/evil_matcher.so
Percolator.LimitMatcher|Percolator.LimitMatcher.entrypoint|build/limit_matcher.so
Percolator.OracleAmmMatcher|Percolator.OracleAmmMatcher.entrypoint|build/oracle_amm_matcher.so
Percolator.EwmaOracle|Percolator.EwmaOracle.entrypoint|build/ewma_oracle.so
Percolator.GovernanceModule|Percolator.GovernanceModule.entrypoint|build/governance_module.so
Percolator.IncentivesModule|Percolator.IncentivesModule.entrypoint|build/incentives_module.so
LIST
    if [ "$certify" = 1 ]; then
      python3 -B scripts/check_certified_artifacts.py --check-build-dir build >"$out/$side.cert_check.log" 2>&1 || echo "CERT_CHECK_FAIL:$side"
    fi
    sha256sum build/*.so > "$out/$side.elf.sha256" 2>/dev/null
  )
}

run_side() { # side order sha
  local side=$1 order=$2 sha=$3
  local dir="$root/w-$side"
  rm -rf "$dir"
  git worktree add -q --detach "$dir" "$sha"
  echo "=== rep $rep: $side ($sha) cold build, position $order ==="
  (
    cd "$dir"
    python3 -B scripts/check_orphans.py >"$out/$side.gates.log" 2>&1
    python3 -B scripts/check_certified_artifacts.py >>"$out/$side.gates.log" 2>&1
    python3 -B scripts/check_docs.py >>"$out/$side.gates.log" 2>&1
  ) || { echo "gate scripts failed for $side"; cat "$out/$side.gates.log"; return 1; }
  (cd "$dir" && timeit "$side" "$order" lake_build lake build) || { echo "lake build failed for $side"; tail -n 40 "$out/$side.lake_build.log"; return 1; }
  (cd "$dir" && timeit "$side" "$order" core_check lake env lean -DwarningAsError=true Percolator/Core/Check.lean) || echo "core_check failed for $side"
  (cd "$dir" && timeit "$side" "$order" dispatch_stmts lake env lean -DwarningAsError=true scripts/DispatchStatements.lean) || echo "dispatch_stmts failed for $side"
  elf_phase "$side" "$order" "$dir"
  df -h "$root" | tail -n1
  rm -rf "$dir/.lake" "$dir/build"
}

if [ $((rep % 2)) -eq 1 ]; then
  run_side base 1 "$base";    run_side patched 2 "$patched"
else
  run_side patched 1 "$patched"; run_side base 2 "$base"
fi

{
  echo "variant=$variant rep=$rep"
  echo "runner_os=$RUNNER_OS runner_arch=$RUNNER_ARCH runner_name=${RUNNER_NAME:-}"
  echo "image=${ImageOS:-}/${ImageVersion:-}"
  echo "nproc=$(nproc)"
  grep -m1 'model name' /proc/cpuinfo
  grep MemTotal /proc/meminfo
  lean --version 2>/dev/null
} > "$out/runner.txt"

touch "$out/base.elf.sha256" "$out/patched.elf.sha256"
if [ -s "$out/base.elf.sha256" ] && diff -q "$out/base.elf.sha256" "$out/patched.elf.sha256" >/dev/null; then
  echo "ELF identity: OK ($(wc -l < "$out/base.elf.sha256") files)" | tee "$out/elf_identity.txt"
else
  echo "ELF identity: DIFFER" | tee "$out/elf_identity.txt"; diff "$out/base.elf.sha256" "$out/patched.elf.sha256"
fi
