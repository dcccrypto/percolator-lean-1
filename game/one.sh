# one.sh NAME: the file of NAME is built, then the game looks for a first alarm. v0 and v9 are the checkout as it is.
set -u
V=$1; OUT=$PWD/../out
build() { # module entry file
  lake build "$1" > "$OUT/build.txt" 2>&1 || { echo "lake build failed" >> "$OUT/note.txt"; tail -30 "$OUT/build.txt"; }
  if LEAN_PATH="$LIB:.lake/build/lib/lean" timeout 5400 "$BIN" build "$1" "$2" -o "new.so" --certify >> "$OUT/build.txt" 2>&1; then echo "$3 certified" >> "$OUT/note.txt"
  elif LEAN_PATH="$LIB:.lake/build/lib/lean" timeout 5400 "$BIN" build "$1" "$2" -o "new.so" >> "$OUT/build.txt" 2>&1; then echo "$3 built, not certified" >> "$OUT/note.txt"
  else echo "$3 NOT BUILT" >> "$OUT/note.txt"; return 1; fi
  mv new.so "build/$3"; sha256sum "build/$3" >> "$OUT/note.txt"
}
CORE="Percolator.Core.Program Percolator.Core.program percolator.so"
case $V in
  v0) build $CORE ;;
  v8) export PENNY=1 HALF=0; python3 ../game/vary.py $V && build Percolator.EwmaOracle Percolator.EwmaOracle.dispatch ewma_oracle.so ;;
  v9) export PENNY=1 HALF=0 ;;
  v1) python3 ../game/vary.py $V && build Percolator.LimitBook Percolator.LimitBook.entry limit_book.so ;;
  v2) python3 ../game/vary.py $V && build Percolator.RewardModule Percolator.Reward.Handlers.dispatch reward_module.so ;;
  v7) python3 ../game/vary.py $V && build Percolator.BufferPoolsModule Percolator.BufferPoolsModule.dispatch buffer_pools.so ;;
  *) python3 ../game/vary.py $V && build $CORE ;;
esac || { cat "$OUT/note.txt"; tail -40 "$OUT/build.txt"; exit 1; }
python3 ../game/same.py | tee -a "$OUT/note.txt"
cat "$OUT/note.txt"
cd svm-runner
cargo +1.97.1 test --release --no-run 2>&1 | tail -2
B=$PWD/$(ls -t target/release/deps/svm_runner-* | grep -v '\.d$' | head -1)
export CARGO_MANIFEST_DIR=$PWD MINUTES=${MINUTES:-20}
for i in 1 2 3 4; do
  if [ "$V" = v0 ] || [ "$V" = v9 ]; then export TRIES=1 GAMES=1000000; else export TRIES=5 GAMES=400; fi
  SEED=$((i * 10000000 + 1)) "$B" play_all_tests::play_find --exact --test-threads 1 --nocapture > "$OUT/find$i.txt" 2>&1 &
done
wait
RUNS=6 SHOW=4 SEED=77 "$B" play_all_tests::play_all --exact --test-threads 1 --nocapture > "$OUT/tally.txt" 2>&1
grep -hc "^TRY" "$OUT"/find*.txt
true
