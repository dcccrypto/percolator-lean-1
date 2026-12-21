import Percolator.Core.Audit.Ledger
import Percolator.Core.Impl.TradeDsl

/-!
# Witness: Audit C13.2 / C14.2 exclude transactions that repeat an account

`Percolator/Core/Audit/Ledger.lean` clause 2 of `CoreBucketVaultLedger` (:135-148) and of
`PflMarginHeaderLedger` (:234-243) assume `LocalTxSetup c ms sg ix pid`, whose field `keys` is
`(ms.map TxAccMeta.key).Nodup`. Core's Op 11 role table lets `ownerS` alias `ownerL`
(`Impl/TradeDsl.lean:166-170`, "allowing same-owner self-account transfers across distinct
portfolios"), so one wallet trading between two of its own portfolios is an accepted
transaction that clause 2 says nothing about. Op 11's own promise and the Verify step theorem
`core_step_preserves_ledger_withCpi` take `AgaveTxBounds`, which has no `Nodup`.
-/
namespace Percolator.Witness.CoreLedger

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit

/-- Op 11: role 5 (`ownerS`) is declared a permitted duplicate of role 3 (`ownerL`). -/
theorem trade_ownerS_may_alias_ownerL : trade6Roles 5 = .dupOf 3 := rfl

/-- Every same-owner Op 11 account list is outside `LocalTxSetup`, hence outside the step
    clauses of C13 and C14, for every chain state. -/
theorem selfTrade_outside_LocalTxSetup (c : Chain) (sg : List Pubkey) (ix : ByteArray)
    (pid dex mkt pflL owner pflS : Pubkey) :
    ¬ LocalTxSetup c (tradeMetas dex mkt pflL owner pflS owner) sg ix pid := by
  intro h
  have hk := h.keys
  simp [tradeMetas] at hk

#print axioms trade_ownerS_may_alias_ownerL
#print axioms selfTrade_outside_LocalTxSetup

end Percolator.Witness.CoreLedger
