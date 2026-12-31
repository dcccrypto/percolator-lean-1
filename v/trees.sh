# trees.sh TREE...: a = newest main; b = a + 7e5b36f3; c = a + direct `lean` call only; p = a + our packing; q = p + c
set -euo pipefail
A=39bf361a3a6c39699d25656029aae15d30f15fa4; V=$PWD/ci/v
tar --zstd -xf svm-0b32dc0c.tzst && rm svm-0b32dc0c.tzst
git -C svm fetch -q https://github.com/aeyakovenko/lean-svm.git main
git -C svm checkout -q -f $A
for t in "$@"; do
  cp -a svm $t
  case $t in
    b) git -C $t apply $V/full.patch ;;
    c) git -C $t apply $V/direct.patch ;;
    p) git -C $t apply $V/pack.patch ;;
    q) git -C $t apply $V/pack.patch; git -C $t apply --recount $V/direct.patch ;;
  esac
  ( cd $t; lake build > ../out/$t-build.log 2>&1 || { tail -40 ../out/$t-build.log; exit 1; }
    # everything the check script builds, so no timed run builds a module
    bash -c "$(sed -n '/^lake build lean-svm/,/ClockReplay$/p' scripts/check-certify-kernel.sh)" > ../out/$t-pre.log 2>&1 || { tail -40 ../out/$t-pre.log; exit 1; }
    echo "tree=$t head=$(git rev-parse --short HEAD) diff: $(git diff --shortstat)" | tee -a ../out/trees.txt )
done
