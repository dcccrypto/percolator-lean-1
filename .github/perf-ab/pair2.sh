#!/usr/bin/env bash
# One runner, one cold build (side A), then in-place side swaps: rebuild only the changed modules + dependents
# as B, then back as A. Same runner, same warm caches, so the swap rebuilds are a controlled pair.
# usage: pair2.sh REP BASE_SHA PATCHED_SHA OUT_DIR
# Odd REP: cold = base. Even REP: cold = patched (order swapped).
set -uo pipefail
rep=$1; base=$2; patched=$3; out=$4
root=$(pwd); mkdir -p "$out"
tsv="$out/times.tsv"
echo -e "rep\tphase\tside\twall_s\tuser_s\tsys_s\tmaxrss_kb\trc" > "$tsv"
files=$(git diff --name-only "$base" "$patched")
echo "$files" > "$out/changed_files.txt"
if echo "$files" | grep -qv '\.lean$'; then echo "non-lean file differs, swap not valid"; exit 2; fi
mods=$(echo "$files" | sed 's/\.lean$//; s#/#.#g')
echo "$mods" > "$out/changed_modules.txt"

timeit() { # phase side cmd...
  local phase=$1 side=$2; shift 2
  local tf; tf=$(mktemp)
  /usr/bin/time -f "%e\t%U\t%S\t%M" -o "$tf" "$@" >"$out/$side.$phase.log" 2>&1
  local rc=$?
  echo -e "$rep\t$phase\t$side\t$(tail -n1 "$tf")\t$rc" >> "$tsv"
  return $rc
}

dir="$root/w"
rm -rf "$dir"
if [ $((rep % 2)) -eq 1 ]; then A=base; Asha=$base; B=patched; Bsha=$patched; else A=patched; Asha=$patched; B=base; Bsha=$base; fi
git worktree add -q --detach "$dir" "$Asha"
cd "$dir"
python3 -B scripts/check_orphans.py >"$out/gates.$A.log" 2>&1 || echo "gate fail $A"
python3 -B scripts/check_certified_artifacts.py >>"$out/gates.$A.log" 2>&1 || echo "gate fail $A"
python3 -B scripts/check_docs.py >>"$out/gates.$A.log" 2>&1 || echo "gate fail $A"

elf_phase_inner() { # side
  local side=$1
  timeit "lean_svm_bin" "$side" lake build lean-svm:lean-svm || return 1
  local bin=".lake/packages/lean-svm/.lake/build/bin/lean-svm"
  export LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean"
  rm -rf build; mkdir -p build
  while IFS='|' read -r mod entry outso; do
    timeit "certify_$(basename "$outso" .so)" "$side" "$bin" build "$mod" "$entry" -o "$outso" --certify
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
  python3 -B scripts/check_certified_artifacts.py --check-build-dir build >"$out/$side.cert_check.log" 2>&1 || echo "CERT_CHECK_FAIL:$side"
  sha256sum build/*.so > "$out/$side.elf.sha256" 2>/dev/null
}

dump_thms() { # side: public theorem names + type hashes, Percolator axioms
  DUMP_OUT="$out/$1.theorems.tsv" timeit "dump_theorems" "$1" lake env lean "$root/.github/perf-ab/dump_theorems.lean"
}

elf_phase() { ( elf_phase_inner "$@" ); }  # subshell: LEAN_PATH export must not leak

swap_to() { # side sha
  local side=$1 sha=$2
  git checkout -q "$sha" -- $files
  for m in $mods; do timeit "inc_$m" "$side" lake build "$m"; done
  timeit "inc_rest" "$side" lake build      # remaining dependents
  timeit "inc_check" "$side" lake build     # no-op sanity (must be fast and rc 0)
}

echo "=== rep $rep: cold build as $A ($Asha) ==="
timeit "cold_build" "$A" lake build || { echo "cold build failed"; tail -n 40 "$out/$A.cold_build.log"; exit 1; }
df -h "$root" | tail -n1
timeit "core_check" "$A" lake env lean -DwarningAsError=true Percolator/Core/Check.lean
timeit "dispatch_stmts" "$A" lake env lean -DwarningAsError=true scripts/DispatchStatements.lean
elf_phase "$A"
dump_thms "$A"
echo "=== swap to $B ==="
swap_to "$B" "$Bsha"
elf_phase "$B"
dump_thms "$B"
git diff --stat "$Bsha" -- . ':!build' | tail -n3 > "$out/tree_vs_$B.txt"
echo "=== swap back to $A ==="
swap_to "$A" "$Asha"
git diff --stat "$Asha" -- . ':!build' | tail -n3 > "$out/tree_vs_$A.txt"
{
  echo "rep=$rep cold=$A"
  echo "runner_os=${RUNNER_OS:-} runner_name=${RUNNER_NAME:-}"
  echo "image=${ImageOS:-}/${ImageVersion:-}"
  echo "nproc=$(nproc)"; grep -m1 'model name' /proc/cpuinfo; grep MemTotal /proc/meminfo; lean --version 2>/dev/null
} > "$out/runner.txt"
if cmp -s "$out/base.theorems.tsv" "$out/patched.theorems.tsv" && [ -s "$out/base.theorems.tsv" ]; then
  echo "theorems identical ($(wc -l < "$out/base.theorems.tsv") public Percolator theorems)" | tee "$out/theorem_identity.txt"
else
  echo "theorems DIFFER or missing" | tee "$out/theorem_identity.txt"; diff "$out/base.theorems.tsv" "$out/patched.theorems.tsv" | head -40
fi
if [ -s "$out/base.elf.sha256" ] && diff -q "$out/base.elf.sha256" "$out/patched.elf.sha256" >/dev/null; then
  echo "ELF identity: OK ($(wc -l < "$out/base.elf.sha256") files)" | tee "$out/elf_identity.txt"
else
  echo "ELF identity: DIFFER" | tee "$out/elf_identity.txt"; diff "$out/base.elf.sha256" "$out/patched.elf.sha256"
fi
cd "$root"; git worktree remove --force "$dir" 2>/dev/null || true
