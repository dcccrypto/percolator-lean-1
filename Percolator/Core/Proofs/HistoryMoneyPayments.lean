import Percolator.Core.Proofs.HistoryMoneyOps
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.WithdrawMoney
import Percolator.Core.Proofs.WithdrawCollateralKept

/-! # `OpMoney` for the calls that move tokens -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.HistoryMoneyPayments

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Booked Percolator.Core.Proofs.HistoryMoneyOps

private theorem read_u32 {a b : ByteArray} (off : Nat) (same : ∀ i, i < 64 ∨ 72 ≤ i → byteArrayRead b i =
    byteArrayRead a i) (out : off + 4 ≤ 64 ∨ 72 ≤ off) : byteArrayReadU32 b off = byteArrayReadU32 a off := by
  unfold byteArrayReadU32
  rw [same off (by omega), same (off + 1) (by omega), same (off + 2) (by omega), same (off + 3) (by omega)]

private theorem read_key {a b : ByteArray} (off : Nat) (same : ∀ i, i < 64 ∨ 72 ≤ i → byteArrayRead b i =
    byteArrayRead a i) (out : off + 32 ≤ 64 ∨ 72 ≤ off) : byteArrayReadPubkey b off = byteArrayReadPubkey a off := by
  unfold byteArrayReadPubkey byteArrayReadU64
  rw [read_u32 off same (by omega), read_u32 (off + 4) same (by omega), read_u32 (off + 8) same (by omega),
    read_u32 (off + 8 + 4) same (by omega), read_u32 (off + 16) same (by omega),
    read_u32 (off + 16 + 4) same (by omega), read_u32 (off + 24) same (by omega),
    read_u32 (off + 24 + 4) same (by omega)]

/-- A token account of which only the balance moved. -/
theorem sameVault_of {a b : ChainAcct} (only : LeanSVM.Verify.OnlyBalance a b) (plain : a.splIsNative = 0) : SameVault a b := by
  obtain ⟨owner, size, lamports, same⟩ := only
  refine ⟨fun live => ?_, ?_, ?_, ?_, ?_, ?_, fun funded => lamports plain ▸ funded⟩
  · have state : b.splState = a.splState := same 108 (by omega)
    exact ⟨owner.trans live.1, size.trans live.2.1, state ▸ live.2.2⟩
  · exact read_key 0 same (by omega)
  · exact read_key 32 same (by omega)
  · exact read_u32 72 same (by omega)
  · exact read_u32 129 same (by omega)
  · exact read_u32 109 same (by omega)

/-- A call that moves tokens into or out of the vault of the DEX `home`, and changes one of its records. The other
    token account may be gone after the transaction. -/
theorem pay_step {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {dep : Deployment} (d : Attempt entry op n)
    (ok : d.ok) (step : Step d.pid d.c d.committed) (numbered : Numbered d.c d.pid) (money : Money dep d.c)
    (pid : d.pid = dep.progId) (absent : ∀ v, OnlyItSigns dep v → v ∉ d.sg)
    {home record src dst mint auth vault : Pubkey} {amount : UInt64}
    (moved : Transferred d.c d.committed mint src dst auth amount)
    (only : d.OnlyChanges [record, src, dst])
    (isHome : DexOf d.c d.pid home) (vaultIs : vault = vaultOf d.c home)
    (signs : auth ∈ d.sg ∨ auth = vault)
    (noToken : (d.c.acctOrEmpty record).data.size ≠ 165)
    (noDex : (d.committed.acctOrEmpty record).data.size ≠ Rec.Dex.size.toNat)
    (live : (d.after.acctOrEmpty record).lamports ≠ 0)
    (elsewhere : ∀ x, x ≠ home → owedBy d.c d.pid x record = 0 ∧ owedBy d.after d.pid x record = 0)
    (books : d.committed.acctOrEmpty vault = d.after.acctOrEmpty vault →
      (d.c.acctOrEmpty vault).lamports ≠ 0 → (d.c.acctOrEmpty vault).splIsNative = 0 →
      OnlyItSigns dep vault → MoneyBooked d.pid home vault [record] d.c d.after)
 : MoneyStep dep d.c d.committed := by
  have survive : ∀ k, (d.after.acctOrEmpty k).lamports ≠ 0 → d.committed.acctOrEmpty k = d.after.acctOrEmpty k := by
    intro k alive
    rw [d.after_eq ok] at alive ⊢
    exact ((removed d.c d.committed k).resolve_right fun gone => alive gone.1).symm
  have recordStays := survive record live
  have size : ∀ k ∈ [src, dst], (d.c.acctOrEmpty k).data.size = 165 ∧ (d.committed.acctOrEmpty k).data.size = 165 := by
    intro k member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨moved.source.2.1, moved.sourceBytes.2.1.trans moved.source.2.1⟩
    · exact ⟨moved.destination.2.1, moved.destinationBytes.2.1.trans moved.destination.2.1⟩
  have clean : ∀ k, (d.committed.acctOrEmpty k).lamports = 0 →
      SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k) ∨
      (d.committed.acctOrEmpty k).data.size = 0 ∨ (d.committed.acctOrEmpty k).data.size = 165 := by
    intro k zero
    by_cases member : k ∈ [record, src, dst]
    · rcases List.mem_cons.mp member with rfl | member
      · rw [recordStays] at zero
        exact absurd zero live
      · exact .inr (.inr (size k member).2)
    · rw [only k member]
      exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  have news := news_of d only fun k member is => by
    have token : (165 : Nat) ≠ Rec.Dex.size.toNat := by decide
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd is.2.1 noDex
    · exact absurd ((size k member).2.symm.trans is.2.1) token
  -- a safe vault keeps its SOL, so it is still there after the transaction
  have vaultStays : ∀ v, (d.c.acctOrEmpty v).lamports ≠ 0 → (d.c.acctOrEmpty v).splIsNative = 0 → v ≠ record →
      (v = src → (d.c.acctOrEmpty v).splDelegateOpt = 0) →
      d.committed.acctOrEmpty v = d.after.acctOrEmpty v ∧
      SameVault (d.c.acctOrEmpty v) (d.committed.acctOrEmpty v) := by
    intro v funded plain notRecord free
    have same : SameVault (d.c.acctOrEmpty v) (d.committed.acctOrEmpty v) := by
      by_cases isSrc : v = src
      · have open_ := free isSrc
        subst isSrc
        exact sameVault_of (moved.sourceByOwner open_) plain
      by_cases isDst : v = dst
      · subst isDst
        exact sameVault_of moved.destinationBytes plain
      exact sameVault_refl (only v (by simp [notRecord, isSrc, isDst]))
    refine ⟨?_, same⟩
    rw [d.after_eq ok]
    exact ((removed d.c d.committed v).resolve_right fun gone => same.funded funded gone.2.2.1).symm
  refine moneyStep_booked d ok step numbered pid clean news fun x was onlyIts old => ?_
  have usable := old.1
  have init : IsLiveSplAccount (d.c.acctOrEmpty (vaultOf d.c x)) := usable.1
  have self : (d.c.acctOrEmpty (vaultOf d.c x)).splOwner = vaultOf d.c x := usable.2.2.1
  have free : (d.c.acctOrEmpty (vaultOf d.c x)).splDelegateOpt = 0 := usable.2.2.2.1
  have plain : (d.c.acctOrEmpty (vaultOf d.c x)).splIsNative = 0 := usable.2.2.2.2.2
  have notRecord : vaultOf d.c x ≠ record := fun same => noToken (same ▸ init.2.1)
  obtain ⟨stays, sameC⟩ := vaultStays _ old.2.1 plain notRecord fun _ => free
  have same : SameVault (d.c.acctOrEmpty (vaultOf d.c x)) (d.after.acctOrEmpty (vaultOf d.c x)) := stays ▸ sameC
  by_cases mine : x = home
  · subst mine
    have held := old.2.1
    rw [← vaultIs] at same stays held plain onlyIts ⊢
    exact booked_of (by simp) (books stays held plain onlyIts) same
  -- the vault of another DEX is another account, and only gets more
  have other : vaultOf d.c x ≠ vault := fun eq =>
    mine (money.apart x home (pid ▸ was) (pid ▸ isHome) (eq.trans vaultIs) (by
      rw [← vaultIs, ← eq]
      exact onlyIts))
  have notSrc : vaultOf d.c x ≠ src := by
    intro isSrc
    have owner : (d.c.acctOrEmpty src).splOwner = src := isSrc ▸ self
    have noDelegate : (d.c.acctOrEmpty src).splDelegateOpt = 0 := isSrc ▸ free
    rcases moved.allowed with owns | ⟨delegated, -⟩
    · have who : auth = vaultOf d.c x := by rw [isSrc, ← owns, owner]
      rcases signs with signed | isVault
      · exact absent _ onlyIts (who ▸ signed)
      · exact other (who.symm.trans isVault)
    · rw [noDelegate] at delegated
      exact absurd delegated (by decide)
  have more : tokens d.c (vaultOf d.c x) ≤ tokens d.after (vaultOf d.c x) := by
    have after := same.live init
    rw [tokens_eq (.inl init.1), tokens_eq (.inl after.1), ← stays]
    by_cases isDst : vaultOf d.c x = dst
    · rw [isDst, moved.arrived]
      exact Nat.le_add_right _ _
    rw [only _ (by simp [notRecord, notSrc, isDst])]
    exact Nat.le_refl _
  have owed : ∀ k, owedBy d.after d.pid x k ≤ owedBy d.c d.pid x k := by
    intro k
    by_cases member : k ∈ [record, src, dst]
    rotate_left
    · exact Nat.le_of_eq (owedBy_same (d.after_of_onlyChanges ok only member))
    rcases List.mem_cons.mp member with rfl | member
    · rw [(elsewhere x mine).1, (elsewhere x mine).2]
      exact Nat.le_refl _
    have long : (d.after.acctOrEmpty k).data.size = 165 ∨ (d.after.acctOrEmpty k).data.size = 0 := by
      rw [d.after_eq ok]
      rcases removed d.c d.committed k with eq | gone
      · rw [eq]
        exact .inl (size k member).2
      · exact .inr gone.2.1
    rw [owedBy_size (by rcases long with e | e <;> rw [e] <;> decide)
      (by rcases long with e | e <;> rw [e] <;> decide)]
    exact Nat.zero_le _
  exact ⟨[], List.nodup_nil, Nat.add_le_add_left more 0, fun k _ => owed k, same⟩

/-! ### The operations -/

/-- A market or portfolio of one DEX records nothing for another. -/
theorem owed_elsewhere {c : Chain} {pid home x k : Pubkey} (is : MarketOf c pid home k ∨ PortfolioOf c pid home k)
    (ne : x ≠ home) : owedBy c pid x k = 0 := by
  have ne' : ¬ home = x := fun e => ne e.symm
  rcases is with h | h
  · rw [owedBy_market h]
    exact ite_eq_right ne'
  · rw [owedBy_portfolio h]
    exact ite_eq_right ne'

private theorem sizes : Rec.Market.size.toNat ≠ 165 ∧ Rec.Portfolio.accountSize.toNat ≠ 165 ∧
    Rec.Market.size.toNat ≠ Rec.Dex.size.toNat ∧ Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat := by decide

theorem payIn (kind : Audit.PayIn.Goal) : OpMoney kind.op := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ absent money step
  let call : Audit.PayIn.Call kind :=
    { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
  have done : call.ok := ok
  have allowed := Audit.PayIn.allowedOfOk kind call done
  obtain ⟨-, -, -, -, -, -, dexIs, takes, signed, vaultIs, -, -, -, -, -, -⟩ := allowed
  have moved := Audit.PayIn.tokensArrive kind call done
  obtain ⟨-, -, taken, -⟩ := Audit.PayIn.goalGetsIt kind call done
  have only := (Audit.PayIn.nothingElseChanges kind call done).1
  obtain ⟨record, dexOld, -⟩ := (Audit.PayIn.takes_iff ..).mp takes
  obtain ⟨now, dexNew, -⟩ := (Audit.PayIn.takes_iff ..).mp taken
  have old : MarketOf call.c call.pid call.dex.key call.goal.key ∨
      PortfolioOf call.c call.pid call.dex.key call.goal.key := by
    cases kind
    · exact .inr ⟨record.2.1, record.2.2.1, record.2.2.2, dexOld⟩
    all_goals exact .inl ⟨record.2.1, record.2.2.1, record.2.2.2, dexOld⟩
  have new : MarketOf call.after call.pid call.dex.key call.goal.key ∨
      PortfolioOf call.after call.pid call.dex.key call.goal.key := by
    cases kind
    · exact .inr ⟨now.2.1, now.2.2.1, now.2.2.2, dexNew⟩
    all_goals exact .inl ⟨now.2.1, now.2.2.1, now.2.2.2, dexNew⟩
  have long : (call.c.acctOrEmpty call.goal.key).data.size = kind.size.toNat := record.2.2.1
  have longNew : (call.after.acctOrEmpty call.goal.key).data.size = kind.size.toNat := now.2.2.1
  have live : (call.after.acctOrEmpty call.goal.key).lamports ≠ 0 := now.1
  have noToken : kind.size.toNat ≠ 165 ∧ kind.size.toNat ≠ Rec.Dex.size.toNat := by
    cases kind
    · exact ⟨sizes.2.1, sizes.2.2.2⟩
    all_goals exact ⟨sizes.1, sizes.2.2.1⟩
  have there : call.committed.acctOrEmpty call.goal.key = call.after.acctOrEmpty call.goal.key :=
    (call.after_survivor done live).symm
  refine pay_step call done step numbered money pid absent moved (record := call.goal.key)
    only ⟨dexIs.2.1, dexIs.2.2.1, dexIs.2.2.2⟩ vaultIs (.inl signed) (long ▸ noToken.1)
    (there ▸ longNew ▸ noToken.2) live (fun x ne => ⟨owed_elsewhere old ne, owed_elsewhere new ne⟩)
    fun stays _ _ _ => (Audit.PayIn.books kind call done stays).1

theorem potPayout (pot : Audit.PotPayout.Pot) : OpMoney pot.op := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ absent money step
  let call : Audit.PotPayout.Call pot :=
    { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
  have done : call.ok := ok
  have allowed := Audit.PotPayout.onlyIf.1 pot call done
  obtain ⟨-, -, -, -, -, -, dexIs, isMkt, mine, -, -, -, vaultIs, -, -, destHas, vaultHas, -⟩ := allowed
  have moved := Audit.PotPayout.tokensArrive pot call done
  have only := (Audit.PotPayout.nothingElseChanges pot call done).1
  obtain ⟨pays, -, is⟩ := Audit.PotPayout.onlyThisPotPays pot call done
  have dexNew : call.mkt.after.dex = call.dex.key := by
    rw [pays]
    cases pot <;> exact mine
  have old : MarketOf call.c call.pid call.dex.key call.mkt.key := ⟨isMkt.2.1, isMkt.2.2.1, isMkt.2.2.2, mine⟩
  have new : MarketOf call.after call.pid call.dex.key call.mkt.key := ⟨is.2.1, is.2.2.1, is.2.2.2, dexNew⟩
  have there : call.committed.acctOrEmpty call.mkt.key = call.after.acctOrEmpty call.mkt.key :=
    (call.after_survivor done is.1).symm
  refine pay_step call done step numbered money pid absent moved (record := call.mkt.key)
    (fun k out => only k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
      exact ⟨out.1, out.2.2, out.2.1⟩))
    ⟨dexIs.2.1, dexIs.2.2.1, dexIs.2.2.2⟩ vaultIs (.inr rfl) (isMkt.2.2.1 ▸ sizes.1)
    (there ▸ is.2.2.1 ▸ sizes.2.2.1) is.1 (fun x ne => ⟨owed_elsewhere (.inl old) ne, owed_elsewhere (.inl new) ne⟩)
    fun _ _ plain _ => (Audit.PotPayout.theMoneyIsThere pot call done
      ⟨vaultHas, destHas, fun native => absurd plain native⟩).1

theorem withdrawCollateral : OpMoney IxOp.withdrawCollateral := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep d ok pid _ numbered _ absent money step
  let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
  have done : call.ok := ok
  have p := Proofs.Withdraw.did done
  obtain ⟨pays, stays, -⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
  have live : (call.after.acctOrEmpty call.pfl.key).lamports ≠ 0 := by
    change call.pfl.new.lamports ≠ 0
    rw [stays.2.1]
    exact stays.1
  have only : call.OnlyChanges [call.pfl.key, call.dest.key, call.vault.key] := p.only
  have dexNew : call.pfl.after.dex = call.dex.key := by
    rw [pays]
    exact p.linked.dexIs
  have was := p.isPortfolio
  have old : PortfolioOf call.c call.pid call.dex.key call.pfl.key :=
    ⟨was.2.1, was.2.2.1, was.2.2.2, p.linked.dexIs⟩
  have longNew : (call.after.acctOrEmpty call.pfl.key).data.size = Rec.Portfolio.accountSize.toNat :=
    stays.2.2.trans was.2.2.1
  have new : PortfolioOf call.after call.pid call.dex.key call.pfl.key := by
    refine ⟨?_, longNew, Proofs.Withdraw.capital_marker (p.pflAfter done) was.2.2.1, dexNew⟩
    change call.pfl.new.owner = call.pid
    rw [stays.2.1]
    exact was.2.1
  have there : call.committed.acctOrEmpty call.pfl.key = call.after.acctOrEmpty call.pfl.key :=
    (call.after_survivor done live).symm
  refine pay_step call done step numbered money pid absent p.paid (record := call.pfl.key)
    (fun k out => only k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
      exact ⟨out.1, out.2.2, out.2.1⟩))
    ⟨p.isDex.2.1, p.isDex.2.2.1, p.isDex.2.2.2⟩ p.linked.vaultIs.symm (.inr rfl) (was.2.2.1 ▸ sizes.2.1)
    (there ▸ longNew ▸ sizes.2.2.2) live (fun x ne => ⟨owed_elsewhere (.inr old) ne, owed_elsewhere (.inr new) ne⟩)
    fun _ _ plain _ => (Proofs.Withdraw.theMoneyIsThere call done
      ⟨p.linked.vaultLives, p.linked.destLives, fun native => absurd plain native⟩).1

end Percolator.Core.Proofs.HistoryMoneyPayments
