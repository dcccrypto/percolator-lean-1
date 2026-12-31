import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.HistoryMoney
import Percolator.Core.Proofs.OwnerStep
import Percolator.Core.Proofs.ResolveStep
import Percolator.Core.Proofs.CreateMarketStep

/-! # `OpMoney` for the calls that move no tokens -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.HistoryMoneyOps

open LeanSVM LeanSVM.Verify Percolator Percolator.Core LeanSVM.Verify.CheckedDispatch
open Percolator.Core.Audit (MarketOf PortfolioOf DexOf owedBy owedByAll tokens)
open Percolator.Core.Audit.Never Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps
open Percolator.Core.Audit.Resolve
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Booked

/-! ### A call that changes records only -/

private theorem sizes : Rec.Market.size.toNat ≠ 165 ∧ Rec.Portfolio.accountSize.toNat ≠ 165 ∧
    Rec.Market.size.toNat ≠ Rec.Dex.size.toNat ∧ Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat := by decide

/-- What a record of the call is before and after: no token account, and a DEX only if it was one. -/
def Record (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).data.size ≠ 165 ∧ ((c'.acctOrEmpty k).data.size ≠ Rec.Dex.size.toNat ∨ DexOf c pid k) ∧
  (c'.acctOrEmpty k).lamports ≠ 0

theorem record_of {pid : Pubkey} {c c' : Chain} {k : Pubkey} {n m : Nat} (was : (c.acctOrEmpty k).data.size = n)
    (is : (c'.acctOrEmpty k).data.size = m) (funded : (c'.acctOrEmpty k).lamports ≠ 0)
    (noToken : n ≠ 165) (noDex : m ≠ Rec.Dex.size.toNat) : Record pid c c' k :=
  ⟨was ▸ noToken, .inl (is ▸ noDex), funded⟩

theorem records_step {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {dep : Deployment}
    (d : Attempt entry op n) (ok : d.ok) (step : Step d.pid d.c d.committed) (numbered : Numbered d.c d.pid)
    (pid : d.pid = dep.progId) {keys : List Pubkey} (only : d.OnlyChanges keys)
    (records : ∀ k ∈ keys, Record d.pid d.c d.after k)
    (money : ∀ x vault, DexOf d.c d.pid x → vault ∉ keys → Booked d.pid x vault d.c d.after) :
    MoneyStep dep d.c d.committed := by
  have same : ∀ k ∈ keys, d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
    intro k member
    have funded := (records k member).2.2
    rw [d.after_eq ok] at funded ⊢
    exact (removed d.c d.committed k).resolve_right fun gone => funded gone.1
  have clean : NoRemains d.c d.committed :=
    noRemains_of d ok only fun k member => .inl (records k member).2.2
  have news := news_of d only fun k member is =>
    (records k member).2.1.elim (fun no => absurd ((same k member) ▸ is.2.1) no) id
  refine moneyStep_booked d ok step numbered pid (fun k z => (clean k z).imp id .inl) news
    fun x was _ old => money x _ was fun member => ?_
  exact (records _ member).1 old.1.1.2.1

/-- A vault that is no record of the call keeps all of it, so the sentence of the operation says the rest. -/
theorem booked_out {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {x vault : Pubkey} {keys : List Pubkey} (once : keys.Nodup) (only : d.OnlyChanges keys) (out : vault ∉ keys)
    (money : MoneyBooked d.pid x vault keys d.c d.after) : Booked d.pid x vault d.c d.after :=
  booked_of once money (sameVault_refl (d.after_of_onlyChanges ok only out))

private theorem one (k : Pubkey) : [k].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

/-! ### The operations -/

theorem price : OpMoney IxOp.updateOracle := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
  have count := (exactly_ok d.fits same ran).1
  let call : Price := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (price_checks call done).2.2.2.2.2.1
  obtain ⟨_, -, -, -, is, only⟩ := price_written call done
  refine records_step call done step numbered pid only (fun k member => ?_) fun x vault _ out =>
    booked_out call done (one _) only out (price_money call done x vault)
  obtain rfl := List.mem_singleton.mp member
  exact record_of was.2.2.1 is.2.2.1 is.1 sizes.1 sizes.2.2.1

theorem windDown : OpMoney IxOp.startWindDown := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
  have count := (exactly_ok d.fits same ran).1
  let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := ((windDown_works call).mp done).2.2.2.1
  obtain ⟨-, -, is, only⟩ := windDown_effect call done
  refine records_step call done step numbered pid only (fun k member => ?_) fun x vault _ out =>
    booked_out call done (one _) only out (windDown_money call done x vault)
  obtain rfl := List.mem_singleton.mp member
  exact record_of was.2.2.1 is.2.2.1 is.1 sizes.1 sizes.2.2.1

theorem initPortfolio : OpMoney IxOp.initPortfolio := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
  have count := (exactly_ok d.fits same ran).1
  let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have old := ((init_works call).mp done).2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, record, -, only⟩ := init_effect call done
  refine records_step call done step numbered pid only (fun k member => ?_) fun x vault _ out =>
    booked_out call done (one _) only out
      (init_money call done x vault fun same => out (List.mem_singleton.mpr same))
  obtain rfl := List.mem_singleton.mp member
  exact record_of old record.2.2.1 record.1 sizes.2.1 sizes.2.2.2

theorem resolve : OpMoney IxOp.resolveMarket := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ :=
    d.ran_routed routes_resolve ok
  have count : d.metas.length = 1 := (exactly_ok d.fits same ran).1
  let call : Audit.Resolve.ResolveCall := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (resolve_onlyIf call done).2.2.2.1
  obtain ⟨_, _, is, only⟩ := resolve_effect call done
  refine records_step call done step numbered pid only (fun k member => ?_) fun x vault _ out =>
    booked_out call done (one _) only out (resolve_money call done x vault)
  obtain rfl := List.mem_singleton.mp member
  exact record_of was.2.2.1 is.2.2.1 is.1 sizes.1 sizes.2.2.1

theorem createMarket : OpMoney IxOp.createMarket := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  let call : Audit.CreateMarket.Call :=
    { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
  have done : call.ok := ok
  have allowed := (Proofs.CreateMarket.works call).mp done
  have old := allowed.2.2.2.2.2.2.2.2.1
  have dexIs := allowed.2.2.2.2.2.2.1
  obtain ⟨only, -, dexData, -, -, -⟩ := Proofs.CreateMarket.effect call done
  have new := (Proofs.CreateMarket.exactlyAsAsked call done).2.1
  obtain ⟨-, -, -, -, dexSize⟩ := Proofs.CreateMarket.accounts call done call.dex.key
  refine records_step call done step numbered pid only (fun k member => ?_) fun x vault _ out => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · refine ⟨?_, .inr ⟨dexIs.2.1, dexIs.2.2.1, dexIs.2.2.2⟩, ?_⟩
      · change call.dex.old.data.size ≠ 165
        rw [dexIs.2.2.1]
        decide
      · change call.dex.new.lamports ≠ 0
        rw [dexData.2.1]
        exact dexIs.1
    · exact record_of old.2.2.1 new.2.2.1 new.1 sizes.1 sizes.2.2.1
  · exact booked_of (one _) (Proofs.CreateMarket.theMoneyIsThere call done x vault fun same => out (by rw [same]; simp))
      (sameVault_refl (call.after_of_onlyChanges done only out))

theorem claimResolved : OpMoney IxOp.claimResolved := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
  have count : d.metas.length = 2 := (exactly_ok d.fits same ran).1
  let call : Audit.Resolve.ClaimCall := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have allowed := claim_onlyIf call done
  have wasM := allowed.2.2.2.2.2.1
  have wasP := allowed.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, mktIs, pflIs, only⟩ := claim_effect call done
  have once : [call.mkt.key, call.pfl.key].Nodup := by
    have apart : call.mkt.key ≠ call.pfl.key :=
      call.apart_of_distinct (i := Impl.Claim.Claim.mkt) (j := Impl.Claim.Claim.pfl) allowed.1 allowed.2.1
        (by change (0 : Fin 2) ≠ 1; decide)
    simp [apart]
  refine records_step call done step numbered pid only (fun k member => ?_) fun x vault _ out => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact record_of wasM.2.2.1 mktIs.2.2.1 mktIs.1 sizes.1 sizes.2.2.1
    · exact record_of wasP.2.2.1 pflIs.2.2.1 pflIs.1 sizes.2.1 sizes.2.2.2
  by_cases mine : call.mkt.before.dex = x
  · subst mine
    exact booked_out call done once only out (claim_money call done vault)
  -- for another dex the two accounts record nothing, before and after
  obtain ⟨pflAfter, mktAfter, _⟩ := claim_effect call done
  have mktDex : call.mkt.after.dex = call.mkt.before.dex := by
    rw [mktAfter]
    unfold settled handOn
    simp only [apply_ite Rec.Market.dex, ite_self]
    rfl
  have pflDex : call.pfl.after.dex = call.pfl.before.dex := by rw [pflAfter]
  have home : call.pfl.before.dex = call.mkt.before.dex := allowed.2.2.2.2.2.2.2.1
  have nothing : ∀ k ∈ [call.mkt.key, call.pfl.key],
      owedBy call.c call.pid x k = 0 ∧ owedBy call.after call.pid x k = 0 := by
    intro k member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · have before : MarketOf call.c call.pid call.mkt.before.dex call.mkt.key := ⟨wasM.2.1, wasM.2.2.1, wasM.2.2.2, rfl⟩
      have after : MarketOf call.after call.pid call.mkt.before.dex call.mkt.key :=
        ⟨mktIs.2.1, mktIs.2.2.1, mktIs.2.2.2, mktDex⟩
      exact ⟨(owedBy_market before).trans (ite_eq_right mine), (owedBy_market after).trans (ite_eq_right mine)⟩
    · have before : PortfolioOf call.c call.pid call.mkt.before.dex call.pfl.key :=
        ⟨wasP.2.1, wasP.2.2.1, wasP.2.2.2, home⟩
      have after : PortfolioOf call.after call.pid call.mkt.before.dex call.pfl.key :=
        ⟨pflIs.2.1, pflIs.2.2.1, pflIs.2.2.2, pflDex.trans home⟩
      exact ⟨(owedBy_portfolio before).trans (ite_eq_right mine), (owedBy_portfolio after).trans (ite_eq_right mine)⟩
  have kept := call.after_of_onlyChanges done only out
  refine ⟨[call.mkt.key, call.pfl.key], once, ?_, fun k apart => ?_, sameVault_refl kept⟩
  · have zero : owedByAll call.after call.pid x [call.mkt.key, call.pfl.key] = 0 := by
      simp [owedByAll, (nothing call.mkt.key (by simp)).2, (nothing call.pfl.key (by simp)).2]
    have held : tokens call.after vault = tokens call.c vault := by
      unfold tokens
      rw [kept]
    change owedByAll call.after call.pid x _ + tokens call.c vault ≤
      owedByAll call.c call.pid x _ + tokens call.after vault
    rw [zero, held]
    omega
  · exact Nat.le_of_eq (owedBy_same (call.after_of_onlyChanges done only apart))

theorem setPortfolioMatcher : OpMoney IxOp.setPortfolioMatcher := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
  have count := (exactly_ok d.fits same ran).1
  let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (matcher_onlyIf call done).2.2.2.2.2.1
  obtain ⟨after, -, -, is, only⟩ := matcher_effect call done
  refine records_step call done step numbered pid only (fun k member => ?_) fun x vault _ out => ?_
  · obtain rfl := List.mem_singleton.mp member
    exact record_of was.2.2.1 is.2.2.1 is.1 sizes.2.1 sizes.2.2.2
  have kept := call.after_of_onlyChanges done only out
  have held : tokens call.after vault = tokens call.c vault := by
    unfold tokens
    rw [kept]
  have owed : ∀ k, owedBy call.after call.pid x k = owedBy call.c call.pid x k := fun k => by
    by_cases record : k ∈ [call.pfl.key]
    rotate_left
    · exact owedBy_same (call.after_of_onlyChanges done only record)
    obtain rfl := List.mem_singleton.mp record
    have dex : call.pfl.after.dex = call.pfl.before.dex := by rw [after]
    have capital : call.pfl.after.capital = call.pfl.before.capital := by rw [after]
    have locked : call.pfl.after.totalLockedMm = call.pfl.before.totalLockedMm := by rw [after]
    have old : PortfolioOf call.c call.pid call.pfl.before.dex call.pfl.key := ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩
    have new : PortfolioOf call.after call.pid call.pfl.before.dex call.pfl.key := ⟨is.2.1, is.2.2.1, is.2.2.2, dex⟩
    rw [owedBy_portfolio old, owedBy_portfolio new]
    change (if _ then call.pfl.after.capital.toNat + call.pfl.after.totalLockedMm.toNat else 0) =
      (if _ then call.pfl.before.capital.toNat + call.pfl.before.totalLockedMm.toNat else 0)
    rw [capital, locked]
  refine ⟨[], List.nodup_nil, ?_, fun k _ => Nat.le_of_eq (owed k), sameVault_refl kept⟩
  exact Nat.le_of_eq (by rw [held]; rfl)

/-- A closed record sends its SOL to an account that may be the vault; it stays the same token account. -/
private theorem vault_paid {a b : ChainAcct} (same : b = { a with lamports := b.lamports })
    (more : a.lamports.toNat ≤ b.lamports.toNat) : SameVault a b := by
  refine ⟨fun live => ?_, ?_, ?_, ?_, ?_, ?_, fun funded zero => funded ?_⟩
  · rw [same]
    exact live
  iterate 5 (rw [same]; rfl)
  rw [zero] at more
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp more)

/-- A call that closes a record without money and pays its SOL to `dest`. -/
theorem close_step {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {dep : Deployment} (d : Attempt entry op n)
    (ok : d.ok) (step : Step d.pid d.c d.committed) (numbered : Numbered d.c d.pid) (pid : d.pid = dep.progId)
    {t dest : Pubkey} (only : d.OnlyChanges [t, dest]) (clean : NoRemains d.c d.committed)
    (paid : d.after.acctOrEmpty dest = { d.c.acctOrEmpty dest with lamports := (d.after.acctOrEmpty dest).lamports })
    (more : (d.c.acctOrEmpty dest).lamports.toNat ≤ (d.after.acctOrEmpty dest).lamports.toNat)
    (record : (d.c.acctOrEmpty t).data.size ≠ 165) (gone : (d.committed.acctOrEmpty t).data.size = 0)
    (money : ∀ x vault, vault ≠ t → MoneyBooked d.pid x vault [t] d.c d.after) : MoneyStep dep d.c d.committed := by
  have news := news_of d only fun k member is => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · have nonempty : (0 : Nat) ≠ Rec.Dex.size.toNat := by decide
      exact absurd (gone.symm.trans is.2.1) nonempty
    have empty : (0 : Nat) ≠ Rec.Dex.size.toNat := by decide
    unfold DexOf at is ⊢
    by_cases zero : (d.committed.acctOrEmpty k).lamports = 0
    · rcases clean k zero with ⟨_, owner, _, data, _⟩ | none_
      · rw [owner, data] at is
        exact is
      · exact absurd (none_.symm.trans is.2.1) empty
    have now : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
      rw [d.after_eq ok]
      exact (removed d.c d.committed k).resolve_right fun gone => zero gone.2.2.1
    rw [← now, paid] at is
    exact is
  refine moneyStep_booked d ok step numbered pid (fun k z => (clean k z).imp id .inl) news fun x _ _ old => ?_
  have out : vaultOf d.c x ≠ t := fun same => record (same ▸ old.1.1.2.1)
  refine booked_of (one t) (money x _ out) ?_
  by_cases isDest : vaultOf d.c x = dest
  · rw [isDest]
    exact vault_paid paid more
  · exact sameVault_refl (d.after_of_onlyChanges ok only (by simp [out, isDest]))

theorem closeAccount : OpMoney IxOp.closeAccount := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
  have count := (exactly_ok d.fits same ran).1
  let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (portfolio_onlyIf call done).2.2.2.2.2.2.1
  obtain ⟨closed, paid, sum, only⟩ := portfolio_closed call done
  refine close_step call done step numbered pid only (closePortfolio_noRemains call done) paid (by omega)
    (was.2.2.1 ▸ sizes.2.1) closed.2.1 (fun x vault apart => portfolio_money call done x vault apart)

open Percolator.Core.Audit in
theorem closeEmptied : OpMoney IxOp.closeEmptied := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
  have count := (exactly_ok d.fits same ran).1
  let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (CloseEmptiedText.onlyIf call done).2.2.2.2.2.1
  obtain ⟨shut, paid, sum, only⟩ := CloseEmptiedText.closed call done
  refine close_step call done step numbered pid only (closeEmptied_noRemains call done) paid (by omega)
    (was.2.2.1 ▸ sizes.2.1) shut.2.1 (fun x vault apart => CloseEmptiedText.money call done x vault apart)

theorem closeMarket : OpMoney IxOp.closeMarket := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ _ _ step
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
  have count := (exactly_ok d.fits same ran).1
  let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (market_onlyIf call done).2.2.2.2.2.1
  obtain ⟨closed, paid, sum, only⟩ := market_closed call done
  exact close_step call done step numbered pid only (closeMarket_noRemains call done) paid (by omega)
    (was.2.2.1 ▸ sizes.1) closed.2.1 (fun x vault apart => market_money call done x vault apart)

end Percolator.Core.Proofs.HistoryMoneyOps
