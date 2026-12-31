# source in a tree: builds the synthetic programs into $PWD/.lake/build/vprog
p=$PWD/.lake/build/vprog; mkdir -p $p
lake build lean-svm LeanSVM.Compiler.CertKernel > /dev/null
cp scripts/cert-scale/Scale.lean $p/
python3 -I scripts/cert-scale/series.py $p/Series.lean 2 4 8 16
lake env lean -R $p -o $p/Series.olean $p/Series.lean
lake env lean -D maxRecDepth=4000 -R $p -o $p/Scale.olean $p/Scale.lean
# prog NAME -> module decl
modof() { case $1 in f*) echo "Series Series.$1";; [sb][0-9]*) echo "Scale Scale.$1";; counter) echo "Examples.Counter Examples.Counter.entrypoint";; mini) echo "LeanSVM.Svm.RealBytesChainProg LeanSVM.Svm.RealBytesChainProg.helperCertFixtureEntry";; arith) echo "LeanSVM.Verify.MeaningArithTest LeanSVM.Verify.MeaningArithTest.entry";; loops) echo "LeanSVM.Verify.MeaningLoopTest LeanSVM.Verify.MeaningLoopTest.loopsEntry";; redeem) echo "LeanSVM.Verify.HandlerClosesTest LeanSVM.Verify.HandlerClosesTest.redeemEntry";; esac; }
extra() { case $1 in counter) echo Examples.Counter;; mini) echo LeanSVM.Svm.RealBytesChainProg;; arith) echo LeanSVM.Verify.MeaningArithTest;; counter) echo "Examples.Counter Examples.Counter.entrypoint";; mini) echo "LeanSVM.Svm.RealBytesChainProg LeanSVM.Svm.RealBytesChainProg.helperCertFixtureEntry";; arith) echo "LeanSVM.Verify.MeaningArithTest LeanSVM.Verify.MeaningArithTest.entry";; loops) echo LeanSVM.Verify.MeaningLoopTest;; redeem) echo LeanSVM.Verify.HandlerClosesTest;; esac; }
