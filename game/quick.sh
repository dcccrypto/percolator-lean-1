# quick.sh PENNY: the files as the repo names them, four players for a few minutes, and the tally of a few games
set -eu
OUT=$PWD/../out; python3 ../game/same.py | tee "$OUT/note.txt"; grep -q "missing: \[\]" "$OUT/note.txt"
cd svm-runner; cargo +1.97.1 test --release --no-run 2>&1 | tail -2
B=$PWD/$(ls -t target/release/deps/svm_runner-* | grep -v '\.d$' | head -1)
export CARGO_MANIFEST_DIR=$PWD MINUTES=3
[ "$1" = 1 ] && export PENNY=1 HALF=0
for i in 1 2 3; do TRIES=40 GAMES=100000 SEED=$((i * 10000000 + 7)) "$B" play_all_tests::play_find --exact --test-threads 1 --nocapture > "$OUT/find$i.txt" 2>&1 & done
RUNS=100000 SHOW=12 ERRORS=1 SEED=77 "$B" play_all_tests::play_all --exact --test-threads 1 --nocapture > "$OUT/tally.txt" 2>&1 &
wait
for s in 10000029 11000033 12000013 20000086 77; do
  ( SEED=$s RUNS=1 STEPS=600 TRACE=1 FROM=500 "$B" play_all_tests::play_all --exact --test-threads 1 --nocapture 2>&1 | tail -c 400000 > "$OUT/replay$s.txt" ) &
done
wait
