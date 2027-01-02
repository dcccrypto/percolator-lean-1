# build.sh NAME: one file. A program's name: the checkout as it is. vN: after the edit of that name; v0 is Core as it is.
set -u
P=$1; OUT=$PWD/../out
BIN=.lake/packages/lean-svm/.lake/build/bin/lean-svm
LIB=.lake/packages/lean-svm/.lake/build/lib/lean
case $P in
  limit_book|propamm|oracle_adapter|ewma_oracle) F=$P ;;
  v1) F=limit_book ;; v2) F=reward_module ;; v7) F=buffer_pools ;; v8) F=ewma_oracle ;; v10) F=incentives_module ;;
  *) F=percolator ;;
esac
case $P in v0) ;; v*) python3 ../game/vary.py "$P" || exit 1 ;; esac
read -r mod entry _ < <(grep " $F.so" ../game/programs.txt)
( time lake build lean-svm:lean-svm ) > "$OUT/build.txt" 2>&1
( time lake build "$mod" ) >> "$OUT/build.txt" 2>&1 || { tail -40 "$OUT/build.txt"; exit 1; }
export LEAN_PATH="$LIB:.lake/build/lib/lean"
if ( time timeout 7200 "$BIN" build "$mod" "$entry" -o "$OUT/$F.so" --certify ) >> "$OUT/build.txt" 2>&1; then how=certified
elif ( time timeout 3600 "$BIN" build "$mod" "$entry" -o "$OUT/$F.so" ) >> "$OUT/build.txt" 2>&1; then how="built, not certified"
else tail -40 "$OUT/build.txt"; exit 1; fi
echo "$P $F.so $how $(sha256sum < "$OUT/$F.so" | cut -c1-64)" | tee "$OUT/note.txt"
grep real "$OUT/build.txt"
