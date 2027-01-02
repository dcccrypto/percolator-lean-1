# long.sh SHARD: the files as the repo names them; four players with seeds of their own until the time is over
set -eu
S=$1; OUT=$PWD/../out
python3 ../game/same.py | tee "$OUT/note.txt"
grep -q "missing: \[\]" "$OUT/note.txt"
cd svm-runner
cargo +1.97.1 test --release --no-run 2>&1 | tail -2
B=$PWD/$(ls -t target/release/deps/svm_runner-* | grep -v '\.d$' | head -1)
export CARGO_MANIFEST_DIR=$PWD MINUTES=${MINUTES:-325} RUNS=100000000 SHOW=40
for i in 1 2 3 4; do
  # short, long and very long lives; the fourth has the coin of a few cents
  case $i in 1) STEPS=600 ;; 2) STEPS=1500 ;; 3) STEPS=3000 ;; 4) STEPS=900; export PENNY=1 HALF=0 ;; esac
  STEPS=$STEPS SEED=$((S * 1000000000 + i * 100000000)) "$B" play_all_tests::play_all --exact --test-threads 1 --nocapture > "$OUT/play$i.txt" 2>&1 &
done
wait
