import Percolator.Core.Audit.PotPayout
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.StoryShown

/-!
# A payment in one DEX, next to the vault of another

`theMoneyIsThere` in the proofs of `PayIn`, `Withdraw` and `PotPayout` also speaks of another DEX with its own vault.
In the history there is one: `otherDex` with `otherVault`. Here are all its premises together, for every kind of
payment, in one state: where Cleo has paid into the portfolio of Ann (`helped`).

The keys of the cross-margin buffer and of the bankruptcy buffer are addresses of the BufferPools program. They sign
when that program calls Core, so the two payouts from them are such calls.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.StoryTwoVaults

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Core.Proofs.Story

/-- In this call another DEX has a locked vault of its own. -/
def NextToAnother {op : UInt8} {n : Nat} (d : Attempt Percolator.Core.program op n) (dex vault dest : Pubkey) : Prop :=
  ∃ dex' vault', DexOf d.c d.pid dex' ∧ (dexAt d.c dex').vaultPda = vault' ∧ dex' ≠ dex ∧ vault' ≠ vault ∧
    Locked d.c d.pid d.sg vault' ∧ vault' ≠ dest

theorem locked {sg : List Pubkey} (no : otherVault ∉ sg) : Locked (chain helped) Story.program sg otherVault :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, no⟩

theorem another : DexOf (chain helped) Story.program otherDex ∧ (dexAt (chain helped) otherDex).vaultPda = otherVault :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ### Payments in -/

/-- Who pays what into which account. -/
def goalOf : PayIn.Goal → Pubkey × Pubkey × Pubkey
  | .portfolio => (ann, annKey, annTokens)
  | _ => (market, saver, poolTokens)

theorem pay_once (kind : PayIn.Goal) :
    ((payMetas (goalOf kind).1 (goalOf kind).2.1 (goalOf kind).2.2).map TxAccMeta.key).Nodup := by
  cases kind
  all_goals decide +kernel

def paid (kind : PayIn.Goal) : PayIn.Call kind :=
  payCall small_helped kind (goalOf kind).1 (goalOf kind).2.1 (goalOf kind).2.2 1000000 (pay_once kind)

theorem paid_ok (kind : PayIn.Goal) : (paid kind).ok := by
  refine PayIn.works kind (paid kind) ?_ ?_
    (setup small_helped (show 7 ≤ MAX_TX_ACCOUNTS by decide) (show 9 ≤ _ by decide) (pay_once kind))
  · cases kind
    all_goals may_pay
  · cases kind
    all_goals has_tokens

theorem payIn (kind : PayIn.Goal) : ∃ d : PayIn.Call kind, d.ok ∧
    FundedTransfer d.source.old d.vault.old d.amount ∧ NextToAnother d d.dex.key d.vault.key d.source.key := by
  refine ⟨paid kind, paid_ok kind, ?_, otherDex, otherVault, another.1, another.2, ?_, ?_, locked ?_, ?_⟩
  · cases kind
    all_goals exact ⟨by decide +kernel, by decide +kernel, fun no => absurd (by decide +kernel) no⟩
  all_goals
    cases kind
    all_goals decide +kernel

/-! ### A withdrawal -/

theorem withdraw : ∃ d : Withdraw.Call, d.ok ∧ FundedTransfer d.vault.old d.dest.old d.amount ∧
    NextToAnother d d.dex.key d.vault.key d.dest.key := by
  refine ⟨withdrawCall small_helped .one annTokens 100000000 out_once, Withdraw.works _ out_allowed out_ready,
    ⟨by decide +kernel, by decide +kernel, fun no => absurd (by decide +kernel) no⟩,
    otherDex, otherVault, another.1, another.2, ?_, ?_, locked ?_, ?_⟩
  all_goals decide +kernel

/-! ### The three pots -/

/-- The key of this pot. -/
def keyOf : PotPayout.Pot → Pubkey
  | .crossMarginBuffer => crossMarginBufferKey
  | .bankruptcyBuffer => bankruptcyBufferKey
  | .reward => rewardKey

def potMetas (pot : PotPayout.Pot) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨market, true⟩, ⟨keyOf pot, false⟩, ⟨poolTokens, true⟩, ⟨mint, false⟩, ⟨vault, true⟩,
    ⟨splTokenProgId, false⟩]

theorem pot_setup (pot : PotPayout.Pot) :
    LocalTxSetup (chain helped) (potMetas pot) [keyOf pot] (amountData pot.op 1000000) Story.program :=
  setup small_helped (by cases pot <;> decide) (show 9 ≤ _ by decide) (by
    cases pot
    all_goals decide +kernel)

def potCall (pot : PotPayout.Pot) : PotPayout.Call pot :=
  call helped (potMetas pot) [keyOf pot] (amountData pot.op 1000000)
    (Nat.le_refl 7) (by cases pot <;> exact ⟨show 0 < 9 by decide, rfl⟩)
    (pot_setup pot)

/-- What the token program needs for a payment out of the vault. -/
theorem vault_ready {bump decimals : UInt8} {dest : ChainAcct} {amount : UInt64}
    (facts : SplTransferFacts ((chain helped).acctOrEmpty vault) ((chain helped).acctOrEmpty mint) dest mint vault
      amount decimals)
    (at_ : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex bump) (pubkeyToBytes Story.program) = pubkeyToBytes vault) :
    Payment.VaultReady Story.program dex bump decimals ((chain helped).acctOrEmpty vault)
      ((chain helped).acctOrEmpty mint) dest vault mint amount :=
  ⟨facts, onlyItSigns.1.1, at_⟩

theorem pot_ok (pot : PotPayout.Pot) : (potCall pot).ok := by
  refine PotPayout.works pot (potCall pot) ?_ ?_ (pot_setup pot)
  · cases pot
    all_goals
      refine ⟨rfl, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        first
          | decided
          | (intro h
             first
             | (cases h; done)
             | (unfold PotPayout.Countable; decide +kernel)
             | exact ⟨by decide +kernel, by decide +kernel⟩)
  · cases pot
    all_goals
      refine vault_ready ?_ (by decide +kernel)
      constructor
      all_goals decide +kernel

theorem potPayout (pot : PotPayout.Pot) : ∃ d : PotPayout.Call pot, d.ok ∧
    FundedTransfer d.vault.old d.dest.old d.amount ∧ NextToAnother d d.dex.key d.vault.key d.dest.key := by
  refine ⟨potCall pot, pot_ok pot, ?_, otherDex, otherVault, another.1, another.2, ?_, ?_, locked ?_, ?_⟩
  · cases pot
    all_goals exact ⟨by decide +kernel, by decide +kernel, fun no => absurd (by decide +kernel) no⟩
  all_goals
    cases pot
    all_goals decide +kernel

end Percolator.Core.Proofs.StoryTwoVaults

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.StoryTwoVaults."
