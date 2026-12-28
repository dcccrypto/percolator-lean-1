import Percolator.Core.Proofs.StoryFunding
open Percolator.Core.Proofs.Story LeanSVM LeanSVM.Verify
def shown (b : ByteArray) : List (Nat × Nat) :=
  ((List.range (b.size / 8)).map fun i => (8 * i, (byteArrayReadU64 b (8 * i)).toNat)).filter (·.2 ≠ 0)
#eval dearOut.map fun l => l.map fun x => (x.1.w0, shown x.2)
