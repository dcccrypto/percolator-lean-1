import Percolator.Core.Proofs.WithdrawWorks
import Percolator.Core.Proofs.Booked

/-! A withdrawal keeps the money of every dex complete. -/
namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Withdraw
open Percolator.Core.Impl Percolator.Core.Impl.Withdraw

theorem theMoneyIsThere :
    ∀ d : Call, d.ok → FundedTransfer d.vault.old d.dest.old d.amount →
    MoneyBooked d.pid d.dex.key d.vault.key [d.pfl.key] d.c d.after ∧
    ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
      MoneyBooked d.pid dex vault [] d.c d.after := by
  intro d ok wrapped
  have p := did ok
  have moved := tokensArrive d ok wrapped
  have new := p.pflAfter ok
  have pflSize : d.pfl.old.data.size = Rec.Portfolio.accountSize.toNat := p.isPortfolio.2.2.1
  have pflIs : PortfolioOf d.c d.pid d.dex.key d.pfl.key :=
    ⟨p.isPortfolio.2.1, pflSize, p.isPortfolio.2.2.2, p.linked.dexIs⟩
  have recordNow : portfolioAt d.after d.pfl.key =
      { portfolioAt d.c d.pfl.key with capital := d.pfl.before.capital - d.amount, bankrupt := 0 } := by
    change Rec.Portfolio.readBytes d.pfl.new.data = _
    rw [new]
    exact capital_written pflSize
  have none {k : Pubkey} (c : Chain) (z : (c.acctOrEmpty k).data.size = 165) (dx : Pubkey) :
      owedBy c d.pid dx k = 0 := Booked.owedBy_size (z ▸ by decide) (z ▸ by decide)
  have vaultNow : (d.after.acctOrEmpty d.vault.key).data.size = 165 := moved.sourceBytes.2.1.trans p.vaultSize
  have destNow : (d.after.acctOrEmpty d.dest.key).data.size = 165 := moved.destinationBytes.2.1.trans p.destSize
  have vaultOld : (d.c.acctOrEmpty d.vault.key).data.size = 165 := p.vaultSize
  have destOld : (d.c.acctOrEmpty d.dest.key).data.size = 165 := p.destSize
  have others (dx k : Pubkey) (hk : k ≠ d.pfl.key) : owedBy d.after d.pid dx k = owedBy d.c d.pid dx k := by
    by_cases h1 : k = d.vault.key
    · subst h1
      rw [none _ vaultNow, none _ vaultOld]
    by_cases h2 : k = d.dest.key
    · subst h2
      rw [none _ destNow, none _ destOld]
    exact Booked.owedBy_same (d.after_of_onlyChanges ok p.only (by simp [hk, h1, h2]))
  have falls (dx : Pubkey) : owedBy d.after d.pid dx d.pfl.key + (if d.dex.key = dx then d.amount.toNat else 0) =
      owedBy d.c d.pid dx d.pfl.key := by
    have still : PortfolioOf d.after d.pid d.dex.key d.pfl.key := by
      refine ⟨?_, ?_, capital_marker (p.pflAfter ok) p.isPortfolio.2.2.1,
        (congrArg Rec.Portfolio.dex recordNow).trans pflIs.2.2.2⟩
      · change d.pfl.new.owner = _
        rw [new]
        exact pflIs.1
      · change d.pfl.new.data.size = _
        rw [new]
        exact (Words.put_size ..).trans pflSize
    rw [Booked.owedBy_portfolio still, Booked.owedBy_portfolio pflIs, recordNow]
    split
    · have enough := p.amounts.1
      have less := UInt64.toNat_sub_of_le d.pfl.before.capital d.amount enough
      have fit := UInt64.le_iff_toNat_le.mp enough
      change (d.pfl.before.capital - d.amount).toNat + d.pfl.before.totalLockedMm.toNat + _ =
        d.pfl.before.capital.toNat + d.pfl.before.totalLockedMm.toNat
      omega
    · rfl
  have leave : tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key := by
    rw [Booked.tokens_eq (.inl (moved.sourceBytes.1.trans moved.source.1)), Booked.tokens_eq (.inl moved.source.1)]
    exact moved.left
  refine ⟨⟨?_, fun k hk => others _ k (by simpa using hk)⟩, fun dex' vault' nd nv lock nt => ⟨?_, fun k _ => ?_⟩⟩
  · have less := falls d.dex.key
    rw [ite_eq_left rfl] at less
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · have clean : vault' ∉ [d.pfl.key, d.dest.key, d.vault.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => lock.1 (e ▸ pflIs.1), nt, nv⟩
    simp only [owedByAll, List.map_nil, List.sum_nil, tokens, d.after_of_onlyChanges ok p.only clean]
  · by_cases hk : k = d.pfl.key
    · subst hk
      have less := falls dex'
      rw [ite_eq_right nd.symm] at less
      exact less
    · exact others dex' k hk

theorem atLeast : Call.AtLeastThisManyAccounts :=
  Handler.atLeast withdraw safe bounded fun d ok => d.ran_routed routed ok

end Percolator.Core.Proofs.Withdraw
