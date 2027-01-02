# build modules one by one, show the errors only
rc=0; mkdir -p ../out
for m in "$@"; do
  s=$SECONDS; lake build $m > ../out/$m.log 2>&1; r=$?; [ $r = 0 ] || rc=1
  echo "== $m rc=$r $((SECONDS-s)) s"; grep -A45 "^error" ../out/$m.log | head -c 15000
done
