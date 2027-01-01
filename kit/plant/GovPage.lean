import Percolator.GovernanceModule
/-! One planted sentence. -/
namespace Percolator.Governance.Audit.ZPlant
/-- A rule of the program, used openly. -/
def Majority : Prop := ∀ yes all live, Percolator.GovernanceModule.strictMajority yes all live = true → 0 < yes.toNat
end Percolator.Governance.Audit.ZPlant
