# run inside svm/:  plant.sh CASE
set -uo pipefail
T1=LeanSVM.Svm.CheckerDeclTest T2=LeanSVM.Svm.CheckerTest T3=LeanSVM.Verify.DslCheckedResultTest
LIB=.lake/build/lib/lean
lake env true  # fetch the toolchain now, so that no output compared below holds the download
git show $BASE:scripts/check-kernel.sh > /tmp/old.sh
sed 's/ \&\& lean --run "\$3" "\$2"//' scripts/check-kernel.sh > scripts/check-kernel-plain.sh
new() { bash scripts/check-kernel.sh "$@"; }
old() { bash /tmp/old.sh "$@"; }
plain() { bash scripts/check-kernel-plain.sh "$@"; }
src() { echo "${1//.//}.lean"; }
compile() { lake env lean -R . -o $LIB/${1//.//}.olean "$(src $1)" || { echo "PLANT DID NOT COMPILE $1"; exit 1; }; }
# a theorem added past the kernel: name, type, value
skip() { f=$(src $1); { echo 'import Lean.Elab.Command'; cat $f; printf '\nset_option debug.skipKernelTC true in\nrun_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .thmDecl { name := `%s, levelParams := [], type := .const ``%s [], value := .const `%s [] }\n' $2 $3 $4; } > /tmp/p; cp /tmp/p $f; compile $1; }
good() { printf '\ntheorem _root_.%s : %s := %s\n' "$2" "$3" "$4" >> $(src $1); compile $1; }
refused() { p=$1; shift; echo "--- $* (must be refused: $p)"; if "$@" > /tmp/log 2>&1; then echo "NOT REFUSED"; tail -5 /tmp/log; exit 1; fi; grep -q -- "$p" /tmp/log || { echo "failed for another reason"; tail -30 /tmp/log; exit 1; }; echo REFUSED; grep -m4 -A3 -- "$p" /tmp/log; }
accepted() { echo "--- $* (accepts)"; "$@" > /tmp/log 2>&1 || { echo "REFUSED"; tail -30 /tmp/log; exit 1; }; tail -3 /tmp/log; }
case $1 in
  target1) skip $T1 plantedSkip False True.intro; refused plantedSkip new $T1 $T2 $T3 ;;
  target2) skip $T2 plantedSkip False True.intro; refused plantedSkip new $T1 $T2 $T3 ;;
  target3) skip $T3 plantedSkip False True.intro; refused plantedSkip new $T1 $T2 $T3 ;;
  shared)  skip LeanSVM.Runtime plantedSkip False True.intro; refused plantedSkip new $T1 $T2 $T3 ;;
  copy-across) # bad proof in target 1, good one of the same name in target 2
    skip $T1 plantedCopy True True; good $T2 plantedCopy True True.intro
    refused plantedCopy old $T1 $T2 $T3
    accepted plain $T1 $T2 $T3
    refused 'kernel rejects plantedCopy' new $T1 $T2 $T3 ;;
  copy-within) # both in every target's closure: today's three runs pass over the bad proof
    skip LeanSVM.Sha256 plantedCopy True True; good LeanSVM.Keccak256 plantedCopy True True.intro
    accepted old $T1 $T2 $T3
    refused 'kernel rejects plantedCopy' new $T1 $T2 $T3 ;;
  self) # a passed-over proof that is its own name, directly and through a second theorem
    git show 10964773:scripts/check_copies.lean > /tmp/copies0.lean
    sed 's#"$(dirname "$0")/check_copies.lean"#/tmp/copies0.lean#' scripts/check-kernel.sh > scripts/check-kernel-v1.sh
    v1() { bash scripts/check-kernel-v1.sh "$@"; }
    cp $(src $T1) /tmp/t1.lean; cp $(src $T2) /tmp/t2.lean
    skip $T1 plantedSelf True plantedSelf; good $T2 plantedSelf True True.intro
    refused plantedSelf old $T1 $T2 $T3
    accepted v1 $T1 $T2 $T3
    refused 'the proof of plantedSelf in .* uses plantedSelf' new $T1 $T2 $T3
    cp /tmp/t1.lean $(src $T1); cp /tmp/t2.lean $(src $T2)
    skip $T1 plantedLoop True plantedStep
    printf '\nset_option debug.skipKernelTC true in\nrun_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .thmDecl { name := `plantedStep, levelParams := [], type := .const ``True [], value := .const `plantedLoop [] }\n' >> $(src $T1); compile $T1
    good $T2 plantedLoop True True.intro
    refused 'planted' old $T1 $T2 $T3
    accepted v1 $T1 $T2 $T3
    refused 'the proof of plantedLoop in .* uses plantedLoop' new $T1 $T2 $T3 ;;
  closed)
    refused NoSuchModule new $T1 LeanSVM.NoSuchModule
    refused 'not a module name' new $T1 '--x'
    refused 'not a module name' new $T1 ''
    mv $LIB/LeanSVM/Verify/Hygiene.olean /tmp/h; refused Hygiene new $T1 $T2; mv /tmp/h $LIB/LeanSVM/Verify/Hygiene.olean
    # a real module with the temporary name (the random source is replaced, to know the name)
    mkdir /tmp/fake; printf '#!/bin/sh\necho " 00 00 00 00 00 00 00 00"\n' > /tmp/fake/od; chmod +x /tmp/fake/od
    cp $LIB/LeanSVM/Types.olean $LIB/KernelReplayAll_0000000000000000.olean
    PATH=/tmp/fake:$PATH refused 'KernelReplayAll_0000000000000000 exists' new $T1 $T2
    rm $LIB/KernelReplayAll_0000000000000000.olean
    good $T1 plantedClash True True.intro; good $T2 plantedClash 'True ∨ True' '.inl True.intro'
    refused plantedClash new $T1 $T2 ;;
  one-argument)
    for m in "" $T3; do old $m > /tmp/a 2>&1; a=$?; new $m > /tmp/b 2>&1; b=$?; echo "args=[$m] exit old=$a new=$b"; cat /tmp/b; diff /tmp/a /tmp/b && echo SAME-OUTPUT || exit 1; [ $a = 0 ] && [ $b = 0 ] || exit 1; done ;;
  gap) # build-and-test.sh steps 0, 1 (the three targets), 1a and 1b with the bad proof left in the source
    skip LeanSVM.Sha256 plantedCopy True True; good LeanSVM.Keccak256 plantedCopy True True.intro
    git diff --stat
    lake build $T1 $T2 $T3 > /tmp/build 2>&1 || { tail -30 /tmp/build; exit 1; }; echo BUILT
    for c in check_reach check_docs check_tactics; do python3 -B scripts/$c.py || exit 1; done
    python3 -B scripts/verify_gate.py LeanSVM/Svm/Checker.lean LeanSVM/Svm/CheckerDeclTest.lean LeanSVM/Svm/CheckerTest.lean LeanSVM/Verify/DslCheckedResultTest.lean || exit 1
    accepted old $T1 $T2 $T3
    accepted old
    accepted new   # one target: the changed script passes over it as well
    refused 'kernel rejects plantedCopy' new $T1 $T2 $T3 ;;
esac
