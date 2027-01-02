# again.sh: every line of again.txt (NAME SEED STEPS PENNY FROM) once more, each step written out
set -eu
OUT=$PWD/../out; python3 ../game/same.py | tee "$OUT/note.txt"; [ -n "${AS:-}" ] || grep -q "missing: \[\]" "$OUT/note.txt"
L=$PWD/../game/again.txt
cd svm-runner; cargo +1.97.1 test --release --no-run 2>&1 | tail -2
B=$PWD/$(ls -t target/release/deps/svm_runner-* | grep -v '\.d$' | head -1)
export CARGO_MANIFEST_DIR=$PWD RUNS=1 WHALE=${WHALE:-1} LOUD=${LOUD:-1097} TRACE=1 ERRORS=1 SHOW=40
while read -r name seed steps penny from; do
  ( [ "$penny" = 1 ] && export PENNY=1 HALF=0; SEED=$seed STEPS=$steps FROM=$from "$B" play_all_tests::play_all --exact --test-threads 1 --nocapture > "$OUT/$name.txt" 2>&1 || true ) &
  while [ "$(jobs -rp | wc -l)" -ge 4 ]; do wait -n || true; done
done < "$L"
wait; gzip -9 "$OUT"/a*.txt || true
