#!/usr/bin/env bash
# `lean-svm certify --kernel-proof` for the programs of programs.json, one line per program.
# Run from the repository root.
#   scripts/certify-programs.sh [--core] [entry...]      (run in the order given)
# Without entries: every program but the core. `--core` adds the core, which always runs last.
# The module of an entry is read from the `build` lines of scripts/build-and-test.sh.
# At most PARALLEL programs run at a time, and one starts only with MIN_GB of memory available.
# `peak` is the largest single process, not the sum of the processes.
# LEAN_SVM_DIR names the lean-svm tree the project is built with, if it is not the fetched package.
set -euo pipefail

JOBS="${CERTIFY_JOBS:-4}"
PARALLEL="${PARALLEL:-2}"
MIN_GB="${MIN_GB:-150}"
LEAN_SVM_DIR="${LEAN_SVM_DIR:-.lake/packages/lean-svm}"
out="build/certify-programs"

# `module entry sha256` of each program to run, the core last
table="$(python3 -I - "$@" <<'PY'
import json, re, sys
args = sys.argv[1:]
core = "--core" in args
wanted = [a for a in args if a != "--core"]
programs = json.load(open("programs.json"))
modules = {m[2]: m[1] for m in re.finditer(r"^build (\S+) (\S+) -o ", open("scripts/build-and-test.sh").read(), re.M)}
is_core = lambda e: e.startswith("Percolator.Core.")
unknown = [e for e in wanted if e not in [p["entry"] for p in programs]]
if unknown:
    sys.exit("not in programs.json: " + " ".join(unknown))
chosen = [p for p in programs
          if (p["entry"] in wanted if wanted else not is_core(p["entry"])) or (core and is_core(p["entry"]))]
# in the order of the arguments, else of programs.json; the core last
for p in sorted(chosen, key=lambda p: (is_core(p["entry"]), wanted.index(p["entry"]) if p["entry"] in wanted else 0)):
    if p["entry"] not in modules:
        sys.exit("no build line for " + p["entry"])
    print(modules[p["entry"]], p["entry"], p["sha256"])
PY
)"

lake build lean-svm:lean-svm $(cut -d' ' -f1 <<<"$table")
bin="$LEAN_SVM_DIR/.lake/build/bin/lean-svm"
[ -x "$bin" ] || { echo "no compiler at $bin" >&2; exit 1; }
rm -rf "$out"
mkdir -p "$out"

available_gb() { awk '/^MemAvailable:/ { print int($2 / 1048576) }' /proc/meminfo; }

one() {
  local module=$1 entry=$2 expected=$3 log="$out/$2.log" times="$out/$2.time" status=0
  /usr/bin/time -o "$times" -f '%e %U %S %M' \
    lake env "$bin" certify "$module" "$entry" --kernel-proof --jobs "$JOBS" >"$log" 2>&1 || status=$?
  local sha hash result wall user sys rss
  sha="$(sed -n 's/^\.so SHA-256 *: *\([0-9a-f]\{64\}\).*/\1/p' "$log" | head -n1)"
  if [ -z "$sha" ]; then hash="no-hash"; elif [ "$sha" = "$expected" ]; then hash="hash-equal"
  else hash="HASH-DIFFERS"; fi
  if [ "$status" = 0 ] && grep -q '^kernel-proof PASS: [^ ]*\.certifiedElf_so ' "$log"; then
    result="PASS"
  else
    result="$(grep -m1 ': error:' "$log" || grep -m1 -E 'FAIL|rror' "$log" ||
      echo "no certifiedElf_so, exit status $status")"
    result="FAIL ${result:0:200}"
  fi
  # GNU time writes a line of its own first when the command fails
  read -r wall user sys rss < <(tail -n1 "$times")
  awk -v e="$entry" -v s="${sha:--}" -v h="$hash" -v r="$result" -v w="$wall" -v u="$user" -v y="$sys" -v m="$rss" \
    'BEGIN { printf "%s  %s  %s  wall %.0f s  cpu %.0f s  peak %.1f GB  %s\n", e, s, h, w, u + y, m / 1048576, r }' \
    | tee -a "$out/summary.txt"
}

while read -r module entry expected; do
  until [ "$(jobs -rp | wc -l)" -lt "$PARALLEL" ] && [ "$(available_gb)" -ge "$MIN_GB" ]; do sleep 30; done
  one "$module" "$entry" "$expected" </dev/null &
done <<<"$table"
wait

total="$(wc -l <<<"$table")"
good="$(grep -c '  hash-equal  .*  PASS$' "$out/summary.txt" || true)"
echo "$good of $total programs pass with the listed hash"
[ "$good" = "$total" ]
