# page.sh: the commands of the page, one after the other, as they stand there
set -eu
O=$PWD/../out
python3 tool/fit.py . > "$O/1.txt" 2>&1
( cd svm-runner; SEED=1 RUNS=20 cargo test --release play_all_tests::play_all -- --nocapture ) > "$O/2.txt" 2>&1
git status --short > "$O/status.txt"
bash tool/build.sh 499 > "$O/3.txt" 2>&1
( cd svm-runner; SEED=1 TRIES=1 GAMES=400 cargo test --release play_all_tests::play_find -- --nocapture ) > "$O/4.txt" 2>&1
n=$(grep -o "seed [0-9]* kind" "$O/4.txt" | head -1 | grep -o "[0-9]*")
( cd svm-runner; SEED=$n SHRINK="NO RESERVE, A GAIN LEFT" cargo test --release play_all_tests::play_shrink -- --nocapture ) > "$O/5.txt" 2>&1
git status --short > "$O/status2.txt"
sha256sum build/*.so build/own/*.so > "$O/sums.txt"
bash tool/build.sh back
sha256sum build/*.so >> "$O/sums.txt"; python3 ../game/same.py > "$O/same.txt"
