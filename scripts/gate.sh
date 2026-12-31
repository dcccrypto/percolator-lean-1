#!/usr/bin/env bash
# Gate before a push: rebase, then build what you changed and every file that imports it directly. Modules that use a
# changed definition or statement only indirectly are counted, not built: the full build after the push checks them.
# The #impl_check of every program that contains a changed file is built too.
#   scripts/gate.sh          rebase on origin/main and build; if main moved, one small second pass; it never pushes
#   scripts/gate.sh --many   also when more than 40 modules are changed or import a change directly
#   scripts/gate.sh --far    also build the modules that use a changed definition indirectly; that can be hundreds
#   scripts/gate.sh --same-bytes   you compiled the programs that the gate names with --certify: their hashes are right
#   scripts/gate.sh --list [base]   only print the list for the changes since base (default: origin/main)
# The list is made from the files on disk after the rebase.
# The second pass builds only the modules that use both the branch and what main got meanwhile. There is never a third:
# the last line names the commits of main that were not built with the branch, and the full build checks them.
set -euo pipefail
help=$(sed -n 2,12p "$0")
cd "$(git rev-parse --show-toplevel)"
many=0 list=0 same=0 build_far=0 base=origin/main far=()
while [ $# -gt 0 ]; do
  case "$1" in
    --many) many=1 ;; --same-bytes) same=1 ;; --far) build_far=1 ;;
    --list) list=1 base=${2:-origin/main}; break ;;
    *) echo "$help"; exit 2 ;;
  esac
  shift
done
is_root() { [[ $1 =~ ^(Main|Tests|Examples|LeanSVM|LeanSVM\.Verify|Percolator|(.*\.)?(PromiseMasterIndex|Check))$ ]]; }
modules() { grep '\.lean$' | grep -v '^scripts/' | sed 's/\.lean$//; s|/|.|g' || true; }

# Fills `build` and `left` (roots, and files that import a root: they pull in nearly everything).
collect() {
  local changed all m imports hit r
  changed=$(git diff --name-only --diff-filter=d "$base" -- | modules)
  gone=$(git diff --name-only --no-renames --diff-filter=D "$base" -- | modules)
  all=$(git ls-files -co --exclude-standard | sort -u | modules)
  build=() left=()
  for m in $all; do
    f=${m//.//}.lean; [ -f "$f" ] || continue
    imports=$(sed -nE 's/^(public )?(meta )?import (all )?([A-Za-z0-9_.]+).*/\4/p' "$f")
    hit=0; grep -qxF "$m" <<<"$changed" && hit=1
    for r in $imports; do
      if ! is_root "$r" && grep -qxF "$r" <<<"$changed"$'\n'"$gone"; then hit=1; fi
    done
    [ $hit = 1 ] || continue
    for r in "$m" $imports; do if is_root "$r"; then hit=2; fi; done
    if [ $hit = 2 ]; then left+=("$m"); else build+=("$m"); fi
  done
  [ ! -f scripts/gate_scope.py ] || for m in $(python3 -B scripts/gate_scope.py implchecks "$base"); do
    [[ " ${build[*]} " = *" $m "* ]] || build+=("$m")
  done
  far=()
  [ ! -f scripts/gate_scope.py ] || for m in $(python3 -B scripts/gate_scope.py importers "$base"); do
    [[ " ${build[*]} " = *" $m "* ]] || far+=("$m")
  done
}

# Second pass. $1: modules the branch changed, $2: modules main changed meanwhile (both with the deleted ones).
# A module is built if it is, or imports, one of each.
collect_both() {
  local m imports r a b root
  build=() left=() far=()
  for m in $(git ls-files -co --exclude-standard | sort -u | modules); do
    f=${m//.//}.lean; [ -f "$f" ] || continue
    imports=$(sed -nE 's/^(public )?(meta )?import (all )?([A-Za-z0-9_.]+).*/\4/p' "$f")
    a=0 b=0 root=0
    for r in "$m" $imports; do
      if is_root "$r"; then root=1; continue; fi
      grep -qxF "$r" <<<"$1" && a=1
      grep -qxF "$r" <<<"$2" && b=1
    done
    [ $a$b = 11 ] || continue
    if [ $root = 1 ]; then left+=("$m"); else build+=("$m"); fi
  done
}

# Hygiene audit of the changed proof files that were built. The full audit imports a root: only the full build runs it.
audit() {
  local m ns file ns_line='^namespace (Percolator\.(Verify|Core\.Kernels\.Specs)[A-Za-z0-9_.]*) *$'
  file=$(mktemp --suffix=.lean)
  for m in $(git diff --name-only --diff-filter=d "$base" -- 'Percolator/Verify/*.lean' | modules); do
    [[ " ${build[*]} " = *" $m "* ]] || continue
    { printf 'import %s\n' "$m" LeanSVM.Verify.Hygiene
      for ns in $(sed -nE "s/$ns_line/\1/p" "${m//.//}.lean" | sort -u); do
        echo "#eval LeanSVM.Verify.Hygiene.auditNamespace \"$ns.\" (allowEmpty := true)"
      done; } >"$file"
    if ! grep -q '^#eval' "$file"; then echo "NOTE $m: no namespace that the audit knows"; continue; fi
    nice -n 10 lake build LeanSVM.Verify.Hygiene && nice -n 10 lake env lean "$file" ||
      { echo "the hygiene audit refuses $m"; rm -f "$file"; exit 1; }
  done
  rm -f "$file"
}

onto_main() { git rebase -q origin/main || { echo "conflict: resolve it, then run the gate again"; exit 1; }; }

# The checks that take no build.
checks() {
  ! git grep -nE '^(<{7}|>{7}) ' || { echo "conflict markers left in the files above"; exit 1; }
  if [ -f scripts/check_orphans.py ]; then
    python3 -B scripts/check_orphans.py || { echo "import the modules above in Percolator.lean"; exit 1; }
  fi
  if [ -f scripts/check_lines.py ]; then
    python3 -B scripts/check_lines.py || { echo "break the lines above"; exit 1; }
  fi
  if [ -f scripts/check_docs.py ]; then
    python3 -B scripts/check_docs.py || { echo "scripts/check_docs.py refuses the Markdown files"; exit 1; }
  fi
  if [ -f scripts/ops_table.py ]; then
    python3 -B scripts/ops_table.py || { echo "OPS.md does not fit the code: scripts/ops_table.py --write"; exit 1; }
  fi
  if [ $same = 0 ] && [ -f scripts/gate_scope.py ]; then
    python3 -B scripts/gate_scope.py programs origin/main ||
      { echo "if a program has the same bytes with --certify: scripts/gate.sh --same-bytes"; exit 1; }
  fi
  ! git log --format='%h %s' origin/main..HEAD | grep -iE '^[0-9a-f]+ wip\b' ||
    { echo "main takes no wip commits: reword the titles above"; exit 1; }
}

report() {
  local deleted
  [ ${#build[@]} = 0 ] || printf '%s\n' "${build[@]}"
  echo "${#build[@]} modules to build; left to the full build: ${left[*]:-none}"
  if [ ${#far[@]} -gt 0 ]; then
    if [ $build_far = 1 ]; then echo "${#far[@]} more modules use a changed definition indirectly: --far builds them too"
    else echo "${#far[@]} more modules use a changed definition indirectly: the full build checks them"; fi
  fi
  deleted=$(git diff --name-status --no-renames --diff-filter=D "$base" -- | cut -f2)
  [ -z "$deleted" ] || printf '%s\n' "NOTE your push deletes these files. Did you mean to?" "$deleted"
  if git diff --name-only "$base" -- | grep -qE '^LeanSVM/(Compiler/|Svm/Checker)|^lakefile|^lake-manifest'; then
    echo "NOTE compiler, certifier, checker or version pin: this list is not enough. Certify programs, ask for a full"
    echo "     build, and let the coordinator read the change before you push."
  fi
}

run_build() {
  if [ ${#build[@]} -gt 40 ] && [ $many = 0 ]; then echo "more than 40 modules: go on with --many"; exit 3; fi
  local targets=("${build[@]}")
  [ $build_far = 0 ] || targets+=("${far[@]}")
  [ ${#targets[@]} = 0 ] || nice -n 10 lake build --wfail "${targets[@]}"
  audit
}

if [ $list = 1 ]; then collect; report; exit 0; fi
[ -z "$(git status --porcelain -uno)" ] || { echo "commit your changes first"; exit 2; }
git fetch -q origin
onto_main
first=$(git rev-parse origin/main)
checks
collect
report
run_build
git fetch -q origin
second=$(git rev-parse origin/main)
if [ "$second" = "$first" ]; then echo "gate green for $(git rev-parse HEAD)"; exit 0; fi

echo "origin/main has moved: a second pass, only for what uses both"
mine=$(git diff --name-only --no-renames "$first" HEAD -- | modules)
theirs=$(git diff --name-only --no-renames "$first" "$second" -- | modules)
onto_main
checks
collect_both "$mine" "$theirs"
report
built=${#build[@]}
run_build
# Whatever came during the second pass is rebased onto and not built.
git fetch -q origin
onto_main
checks
late=$(git log --format=%h "$second"..origin/main | paste -sd' ' -)
echo "gate green for $(git rev-parse HEAD); main not built with the branch (only $built modules that use both):" \
  "$(git log --format=%h "$first".."$second" | paste -sd' ' -); not built at all: ${late:-none}"
