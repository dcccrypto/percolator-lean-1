v=$1; K=../k/kit; P=Percolator/Core
say() { echo; echo "######## $*"; }
cp $K/TakeoverNumbers.lean $P/Audit/TakeoverNumbers.lean
say "the twelve sentences"; lake env lean $K/All.lean 2>&1 | head -20
say "page"; lake build Percolator.Core.Audit.TakeoverNumbers 2>&1 | tail -15
say "proof of the page"; lake env lean $K/TakeoverNumbersProof.lean 2>&1 | head -80; echo "exit ${PIPESTATUS[0]}"
for f in $K/Alice-$v*.lean; do say "$f"; (time lake env lean $f) 2>&1 | head -60; done
say "Missing.lean"; lake env lean $K/Missing.lean 2>&1 | head -30; echo "exit ${PIPESTATUS[0]}"
if [ $v = main ]; then
  say "Machine.lean as it is"; (time lake env lean $K/Machine.lean) 2>&1 | head -40
  cp $K/plant/Words.lean $P/ZWords.lean; cp $K/plant/CorePage.lean $P/Audit/ZPlant.lean
  cp $K/plant/GovPage.lean Percolator/Governance/Audit/ZPlant.lean
  lake build Percolator.Core.Audit.ZPlant Percolator.Governance.Audit.ZPlant 2>&1 | tail -20
  say "their tool, all programs, four planted"; (time lake env lean $K/ToolTheirs.lean) 2>&1 | head -120
  say "by file, all programs, four planted"; (time lake env lean $K/ToolMine.lean) 2>&1 | head -260
fi
