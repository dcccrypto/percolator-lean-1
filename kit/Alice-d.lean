import Percolator.Core.Audit.TakeoverNumbers
import Percolator.Core.Proofs.TakeoverExampleCredit
open Percolator.Core.Audit.TakeoverText Percolator.Core.Proofs.TakeoverExample.Credit
theorem refused : ¬ NeededInNumbers := fun p =>
  absurd (p call_ happened (by decide +kernel)) (by decide +kernel)
#print axioms refused
#eval (call_.hit.held, call_.hit.needed, call_.hit.smallest)
