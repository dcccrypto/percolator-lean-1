# fresh.sh PENNY: new games on the files as the repo names them, four players for some minutes, settings of the long run
set -eu
OUT=$PWD/../out; python3 ../game/same.py | tee "$OUT/note.txt"; grep -q "missing: \[\]" "$OUT/note.txt"
cd svm-runner; cargo +1.97.1 test --release --no-run 2>&1 | tail -2
B=$PWD/$(ls -t target/release/deps/svm_runner-* | grep -v '\.d$' | head -1)
export CARGO_MANIFEST_DIR=$PWD MINUTES=${MINUTES:-8} RUNS=100000000 SHOW=40
[ "$1" = 1 ] && export PENNY=1 HALF=0
i=0; for steps in 600 900 1500 3000; do i=$((i+1))
  STEPS=$steps SEED=$((730000000000 + $1 * 50000000000 + i * 100000000)) "$B" play_all_tests::play_all --exact --test-threads 1 --nocapture > "$OUT/play$i.txt" 2>&1 & done
wait
