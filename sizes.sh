# Bytes of the nine example programs that build-and-test.sh compiles, at the commit that is built in svm/.
mkdir -p build
grep '^lake exe lean-svm build ' scripts/build-and-test.sh | while read -r _ _ _ _ mod entry _ out; do
  lake exe lean-svm build "$mod" "$entry" -o "$out" < /dev/null > /dev/null 2>&1 && echo "SIZE $1 $(basename "$out") $(stat -c %s "$out")" || echo "SIZE $1 $(basename "$out") FAILED"
done
