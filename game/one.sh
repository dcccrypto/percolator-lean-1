# one.sh NAME: the file of NAME is built, then the game looks for a first alarm. v0 and v9 are the checkout as it is.
set -u
V=$1; OUT=$PWD/../out
for f in limit_book propamm oracle_adapter ewma_oracle; do cp ../got/b-$f/$f.so build/; done
echo "as the repo names them: $(python3 ../game/same.py)" | tee "$OUT/note.txt"
case $V in v9) ;; *) cp ../got/b-$V/*.so build/; cat ../got/b-$V/note.txt | tee -a "$OUT/note.txt"; cp ../got/b-$V/build.txt "$OUT/" ;; esac
case $V in v8|v9) export PENNY=1 HALF=0 ;; esac
echo "with the file of $V: $(python3 ../game/same.py)" | tee -a "$OUT/note.txt"
cd svm-runner
B=$PWD/../../got/player/player; chmod +x "$B"
export CARGO_MANIFEST_DIR=$PWD MINUTES=${MINUTES:-20}
for i in 1 2 3 4; do
  if [ "$V" = v0 ] || [ "$V" = v9 ]; then export TRIES=1 GAMES=1000000; else export TRIES=5 GAMES=400; fi
  SEED=$((i * 10000000 + 1)) "$B" play_all_tests::play_find --exact --test-threads 1 --nocapture > "$OUT/find$i.txt" 2>&1 &
done
wait
RUNS=6 SHOW=4 SEED=77 "$B" play_all_tests::play_all --exact --test-threads 1 --nocapture > "$OUT/tally.txt" 2>&1
# the shortest story of the four first finds, side by side
n=0
grep -h " found games" "$OUT"/find*.txt | sed -E 's/.* seed ([0-9]+) kind \[(.*)\]/\1|\2/' | head -4 | while IFS='|' read -r seed kind; do
  n=$((n + 1)); SEED=$seed SHRINK="$kind" timeout 900 "$B" play_all_tests::play_shrink --exact --test-threads 1 --nocapture > "$OUT/story$n.txt" 2>&1 &
done
while pgrep -f play_shrink > /dev/null; do sleep 2; done
grep -hc "^TRY" "$OUT"/find*.txt
true
