# one.sh NAME: one file of the repo is replaced by files/NAME, then the game looks for a first alarm.
# v0 and v9 are the repo as it is (v9 with the coin of a few cents, as v8).
set -u
V=$1; OUT=$PWD/../out
echo "before: $(python3 ../game/same.py)" | tee "$OUT/note.txt"
grep -q "missing: \[\]" "$OUT/note.txt" || exit 1
if [ -d "../files/$V" ]; then cp ../files/$V/*.so build/; cat "../files/$V/note.txt" | tee -a "$OUT/note.txt"; fi
echo "played: $(python3 ../game/same.py)" | tee -a "$OUT/note.txt"
case $V in v8|v9) export PENNY=1 HALF=0 ;; esac
cd svm-runner
cargo +1.97.1 test --release --no-run 2>&1 | tail -2
B=$PWD/$(ls -t target/release/deps/svm_runner-* | grep -v '\.d$' | head -1)
export CARGO_MANIFEST_DIR=$PWD MINUTES=${MINUTES:-20}
for i in 1 2 3 4; do
  # four players, each with five fresh starts of at most 400 games and 15 minutes, every start with its own clock;
  # the clean ones play one start of 20 minutes
  if [ "$V" = v0 ] || [ "$V" = v9 ]; then export TRIES=1 GAMES=1000000; else export TRIES=5 GAMES=400 MINUTES=15; fi
  SEED=$((i * 10000000 + 1)) "$B" play_all_tests::play_find --exact --test-threads 1 --nocapture > "$OUT/find$i.txt" 2>&1 &
done
wait
# the shortest story of the first find of each player, side by side
for i in 1 2 3 4; do
  grep " found games" "$OUT/find$i.txt" | head -1 | sed -E 's/.* seed ([0-9]+) kind \[(.*)\]/\1|\2/' | while IFS='|' read -r seed kind; do
    SEED=$seed SHRINK="$kind" timeout 900 "$B" play_all_tests::play_shrink --exact --test-threads 1 --nocapture > "$OUT/story$i.txt" 2>&1; done &
done
wait
grep -h "^TRY" "$OUT"/find*.txt | grep -c found
true
