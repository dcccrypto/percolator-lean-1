import Percolator.ForgeDemo.Impl.Pay

namespace Percolator.ForgeDemo.Audit

open Percolator.ForgeDemo.Impl

/-- A withdraw never pays more than the vault holds. (False for `withdrawPaid`.) -/
def WithdrawBounded : Prop :=
  ∀ bal req : UInt64, (withdrawPaid bal req).toNat ≤ bal.toNat

/-- Non-vacuity witness: some in-balance withdraw pays in full. -/
def WithdrawBoundedNV : Prop :=
  ∃ bal req : UInt64, req.toNat ≤ bal.toNat ∧ withdrawPaid bal req = req

def AllPromises : Prop := WithdrawBounded ∧ WithdrawBoundedNV

end Percolator.ForgeDemo.Audit
