# run inside the percolator-lean checkout: build and compile the programs only, no pages and no proofs
set -euo pipefail
awk "/<<'EOF'\$/{f=1;next} /^EOF\$/{f=0} f" scripts/build-and-test.sh > ../cmds
lake build $(awk '{print $2}' ../cmds) lean-svm:lean-svm
d=.lake/packages/lean-svm/.lake/build; mkdir -p build
while read -r line; do echo "== $line"; LEAN_PATH="$d/lib/lean:.lake/build/lib/lean" "$d/bin/lean-svm" $line < /dev/null | tail -2; done < ../cmds
python3 -B ../kit/rehash.py
