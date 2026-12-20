/-! Repro program (#247 layout): a withdraw payout with a missing balance check. -/

namespace Percolator.ForgeDemo.Impl

/-- Amount paid to a user who asks for `req` from a vault holding `bal`.
    BUG: pays `req` without checking `req ≤ bal`. -/
def withdrawPaid (_bal req : UInt64) : UInt64 := req

end Percolator.ForgeDemo.Impl
