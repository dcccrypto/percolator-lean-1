import LeanSVM.Verify.ChecksInside
import Percolator.Core.Program
import Percolator.PropAmm
import Percolator.LimitBook
import Percolator.BufferPoolsModule
import Percolator.RewardModule
import Percolator.GovernanceModule
import Percolator.IncentivesModule
import Percolator.OracleAdapter
import Percolator.EwmaOracle

/-!
# No check reads past the end of an account

In the model a read past the end of an account's data gives 0; on Solana it fails (lean-svm#136). `ChecksInside`
says that this cannot make a difference to what an instruction decides: every field that its checks read lies inside
its account or the instruction, for all accounts and all instruction data.

`ChecksInside` is lean-svm's (`LeanSVM.Verify.ChecksInside`).

Not in this statement: the address checks, which run before them and test the lengths themselves (read in lean-svm);
what runs after the checks (loops over passed accounts, matcher quotes, calls); and the compiled program.

It is about the program as a function. A read past the end whose result changes nothing would not show, because the
model gives 0 there. The compiled read-bounds check (lean-svm#136) is what will cover that, the loops and the calls.
-/
set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify

/-! ## One sentence per program: no instruction's checks read past the end -/

def CoreChecksInside : Prop := ChecksInside Core.program
def PropAmmChecksInside : Prop := ChecksInside PropAmm.entry
def LimitBookChecksInside : Prop := ChecksInside LimitBook.entry
def BufferPoolsChecksInside : Prop := ChecksInside BufferPoolsModule.dispatch
def RewardChecksInside : Prop := ChecksInside Reward.Handlers.dispatch
def GovernanceChecksInside : Prop := ChecksInside GovernanceModule.dispatch
def IncentivesChecksInside : Prop := ChecksInside Incentives.entry
def OracleAdapterChecksInside : Prop := ChecksInside Oracle.Adapter.dispatch
def EwmaOracleChecksInside : Prop := ChecksInside EwmaOracle.dispatch

end Percolator
