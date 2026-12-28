import Percolator.Core.Proofs.TakeoverExampleNeededChain

/-! The one calculation of this example, evaluated by the kernel. -/

set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Needed
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


theorem checked : (written chain asked passed).any (fun o => decide (heldBy chain o)) = true := by
  decide +kernel

end Percolator.Core.Proofs.TakeoverExample.Needed
