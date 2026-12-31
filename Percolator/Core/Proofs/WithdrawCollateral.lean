import Percolator.Core.Proofs.WithdrawRan
import Percolator.Core.Proofs.PassedMarket
import Percolator.Core.Proofs.MarketWrites
import Percolator.Core.Proofs.CleanWord

/-! Proofs of the promises in `Audit/WithdrawCollateral.lean` that say what a successful withdrawal did. -/
namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Audit.Positions Percolator.Core.Audit.Withdraw
open Percolator.Core.Impl Percolator.Core.Impl.Withdraw Percolator.Core.Impl.Withdraw.Withdraw

/-- The portfolio after its free money was written. -/
theorem capital_written {a : ByteArray} {v : UInt64} (size : a.size = Rec.Portfolio.accountSize.toNat) :
    Rec.Portfolio.readBytes (Words.put a [(104, v), (0, Rec.Portfolio.cleanWord)]) =
      { Rec.Portfolio.readBytes a with capital := v, bankrupt := 0 } :=
  (CleanWord.clean (size ▸ (by decide)) v).1

theorem capital_marker {a b : ChainAcct} {v : UInt64}
    (new : b = { a with data := Words.put a.data [(104, v), (0, Rec.Portfolio.cleanWord)] })
    (size : a.data.size = Rec.Portfolio.accountSize.toNat) :
    byteArrayReadU32 b.data 0 = Rec.Portfolio.marker := by
  rw [new]
  exact (CleanWord.clean (size ▸ (by decide)) v).2

theorem capital_legs {a : ByteArray} {v : UInt64} (j : Nat) :
    Audit.positionIn (Words.put a [(104, v), (0, Rec.Portfolio.cleanWord)]) j = Audit.positionIn a j := by
  rw [Words.positionIn_eq, Words.positionIn_eq]
  refine Words.leg_other (fun w hw => ?_) a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine .inr ?_
    change 104 + 8 ≤ 136 + j * 96
    omega
  · refine .inr ?_
    change 0 + 8 ≤ 136 + j * 96
    omega

theorem key_mem (d : Call) (i : Fin 7) : d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough) ∈ d.metas :=
  List.getElem_mem _

/-- The size that the program compared is the size. -/
theorem sized (d : Call) {m : TxAccMeta} (mem : m ∈ d.metas) {n : UInt64}
    (h : UInt64.ofNat (d.c.acctOrEmpty m.key).data.size = n) : (d.c.acctOrEmpty m.key).data.size = n.toNat := by
  rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 m mem))]

/-- A position is ready for the program exactly when it is what the promise asks for. -/
theorem ready_iff (d : Call) (unique : ((d.metas.take 7).map (·.key)).Nodup) (l : Rec.Leg) :
    HasReadyMarket d.c.slot d.pid (seenBy d).rest l ↔
      d.Passes l.market ∧ PositionIsReady d.c.slot l (Audit.marketAt d.c l.market) := by
  have places := PassedMarket.passed_iff (ms := d.metas) (n := 7) (key := l.market) unique
  constructor
  · rintro ⟨e, found, owner, live, size, magic, ready⟩
    obtain ⟨j, after, rfl, key, fresh⟩ := PassedMarket.find_iff.mp found
    change (d.c.acctOrEmpty d.metas[j].key).owner = d.pid at owner
    change (d.c.acctOrEmpty d.metas[j].key).lamports ≠ 0 at live
    change UInt64.ofNat (d.c.acctOrEmpty d.metas[j].key).data.size = _ at size
    change byteArrayReadU32 (d.c.acctOrEmpty d.metas[j].key).data 0 = _ at magic
    change PositionIsReady _ _ (Rec.Market.readBytes (d.c.acctOrEmpty d.metas[j].key).data) at ready
    have size := sized d (m := d.metas[j]) (List.getElem_mem _) size
    rw [key] at owner live size magic ready
    exact ⟨⟨⟨live, owner, size, magic⟩, places.mpr ⟨j, after, key, fresh⟩⟩, ready⟩
  · rintro ⟨⟨⟨live, owner, size, magic⟩, passed⟩, ready⟩
    obtain ⟨j, after, key, fresh⟩ := places.mp passed
    refine ⟨_, PassedMarket.find_iff.mpr ⟨j, after, rfl, key, fresh⟩, ?_⟩
    change (d.c.acctOrEmpty d.metas[j].key).owner = d.pid ∧ (d.c.acctOrEmpty d.metas[j].key).lamports ≠ 0 ∧
      UInt64.ofNat (d.c.acctOrEmpty d.metas[j].key).data.size = Rec.Market.size ∧
      byteArrayReadU32 (d.c.acctOrEmpty d.metas[j].key).data 0 = Rec.Market.marker ∧
      PositionIsReady d.c.slot l (Rec.Market.readBytes (d.c.acctOrEmpty d.metas[j].key).data)
    rw [key]
    exact ⟨owner, live, by rw [size, UInt64.ofNat_toNat], magic, ready⟩

/-- The open positions, place by place. -/
theorem positions_iff (d : Call) {P : Rec.Leg → Prop} : (∀ l ∈ d.positions, P l) ↔
    ∀ j < MAX_LEGS.toNat, isOpen (Audit.positionIn d.pfl.old.data j) = true →
      P (Audit.positionIn d.pfl.old.data j) := by
  have same (l : Rec.Leg) : isOpen l = true ↔ l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT := by
    simp [isOpen]
  have member (l : Rec.Leg) : l ∈ d.positions ↔
      ∃ j < MAX_LEGS.toNat, Audit.positionIn d.pfl.old.data j = l ∧ isOpen l = true := by
    unfold Call.positions Audit.Positions.positions
    rw [List.mem_filter, List.mem_filter, List.mem_map, same, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨j, small, is⟩, active⟩, side⟩
      exact ⟨j, List.mem_range.mp small, is, active, side⟩
    · rintro ⟨j, small, is, active, side⟩
      exact ⟨⟨⟨j, List.mem_range.mpr small, is⟩, active⟩, side⟩
  constructor
  · intro all j small isOpen
    exact all _ ((member _).mpr ⟨j, small, rfl, isOpen⟩)
  · intro all l hl
    obtain ⟨j, small, rfl, isOpen⟩ := (member l).mp hl
    exact all j small isOpen

/-- A passed account whose content changed was passed writable. -/
theorem writable_of_changed {d : Call} (ok : d.ok) {k : Pubkey}
    (changed : d.committed.acctOrEmpty k ≠ d.c.acctOrEmpty k) : metaIsWritable d.metas k = true := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  refine Bool.not_eq_false _ ▸ fun no => changed ?_
  rw [committed]
  unfold Chain.acctOrEmpty
  rw [commitIx_readOnly_eq _ _ _ _ no]

namespace Did
variable {d : Call} (p : Did d)
include p

theorem isDex : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker :=
  have size : UInt64.ofNat d.dex.old.data.size = Rec.Dex.size := p.dexIs.exactSize _ rfl
  have marker : byteArrayReadU32 d.dex.old.data 0 = Rec.Dex.marker := p.dexIs.tag 0 _ rfl
  ⟨p.dexIs.lamports rfl, p.dexIs.owner, sized d (key_mem d dex) size, marker⟩

theorem isPortfolio : IsRecord d.pfl.old d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker :=
  have size : UInt64.ofNat d.pfl.old.data.size = Rec.Portfolio.accountSize := p.pflIs.exactSize _ rfl
  have marker : byteArrayReadU32 d.pfl.old.data 0 = Rec.Portfolio.marker := p.pflIs.tag 0 _ rfl
  ⟨p.pflIs.lamports rfl, p.pflIs.owner, sized d (key_mem d pfl) size, marker⟩

theorem vaultSize : d.vault.old.data.size = 165 := p.paid.source.2.1
theorem destSize : d.dest.old.data.size = 165 := p.paid.destination.2.1

theorem amounts : d.amount ≤ d.pfl.before.capital ∧ d.stays < 2 ^ 64 ∧ d.pfl.before.totalIm.toNat ≤ d.stays :=
  (left_iff.mp p.sums).2

theorem some_ : 0 < d.amount.toNat := UInt64.lt_iff_toNat_lt.mp p.linked.amount

/-- The portfolio is no token account. -/
theorem notPaid : d.pfl.key ∉ [d.vault.key, d.dest.key] := by
  have size : (d.c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat := p.isPortfolio.2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e] at size
    exact absurd ((show (d.c.acctOrEmpty d.vault.key).data.size = 165 from p.vaultSize).symm.trans size) (by decide)
  · rw [e] at size
    exact absurd ((show (d.c.acctOrEmpty d.dest.key).data.size = 165 from p.destSize).symm.trans size) (by decide)

theorem pflAfter (ok : d.ok) : d.pfl.new = { d.pfl.old with
    data := Words.put d.pfl.old.data [(104, d.pfl.before.capital - d.amount), (0, Rec.Portfolio.cleanWord)] } := by
  refine (d.newData ok p.wrote (i := pfl)
    (words := [(104, d.pfl.before.capital - d.amount), (0, Rec.Portfolio.cleanWord)]) (.head _) p.notPaid
    p.isPortfolio.1 Rec.Portfolio.readBytes).trans ?_
  rw [Words.afterWrites_eq]

theorem positionIs {l : Rec.Leg} (h : l ∈ d.positions) :
    d.Passes l.market ∧ PositionIsReady d.c.slot l (Audit.marketAt d.c l.market) :=
  (positions_iff d (P := fun l => d.Passes l.market ∧ PositionIsReady d.c.slot l (Audit.marketAt d.c l.market))).mpr
    (fun j small isOpen => (ready_iff d p.unique _).mp (p.ready j small isOpen)) l h

theorem vaultWritable (ok : d.ok) : d.vault.writable := writable_of_changed ok fun same => by
  have left := p.paid.left
  rw [show d.committed.acctOrEmpty d.vault.key = _ from same] at left
  have left : d.vault.old.splAmount.toNat + d.amount.toNat = d.vault.old.splAmount.toNat := left
  have := p.some_
  omega

theorem destWritable (ok : d.ok) : d.dest.writable := writable_of_changed ok fun same => by
  have more := p.paid.arrived
  rw [show d.committed.acctOrEmpty d.dest.key = _ from same] at more
  have more : d.dest.old.splAmount.toNat = d.dest.old.splAmount.toNat + d.amount.toNat := more
  have := p.some_
  omega

theorem only : d.OnlyChanges [d.pfl.key, d.dest.key, d.vault.key] :=
  d.onlyChanges p.wrote (fun w hw => by
    rcases List.mem_singleton.mp hw with rfl
    exact .head _) (fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    exact .inr hk.symm)

end Did

/-! ### The sentences -/

theorem long {d : Call} (ok : d.ok) : 9 ≤ d.ix.size := by
  obtain ⟨post, run, accepted⟩ := ok
  have run : Handler.entry withdraw getClockSlot PErr.aliasedAccounts ACC_MEM_LO d.start = .ok () post :=
    (d.at_start routed).symm.trans run
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have stack : d.start.stackSp = STACK_MEM_HI := rfl
  have now : d.start.slot = d.c.slot := rfl
  have silent : d.start.cpiCalls = [] := rfl
  obtain ⟨_, _, _, _, _, _, long, _⟩ :=
    Handler.ran_from withdraw (safe _) (bounded _) d.fits same stack now silent run
  exact long

theorem allowed_of_ok (d : Call) (ok : d.ok) : d.Allowed := by
  have p := did ok
  have mine {l : Rec.Leg} (h : l ∈ Audit.Positions.positions d.c d.pfl.key) (side : l.side ≠ SIDE_FLAT) :=
    p.positionIs (List.mem_filter.mpr ⟨h, decide_eq_true side⟩)
  exact ⟨⟨p.unique, long ok, p.pflIs.writable rfl, p.destWritable ok, p.vaultWritable ok, p.isDex, p.isPortfolio,
      p.linked.dexIs, p.linked.ownerIs, p.signed, p.linked.vaultIs.symm, p.linked.mintIs.symm, p.classic,
      p.linked.destLives, p.linked.vaultLives, p.linked.amount, p.amounts.1, p.amounts.2.1⟩, p.amounts.2.2,
    fun l h side => (mine h side).2.settled, fun l h side => (mine h side).2.young,
    fun l h => ⟨(p.positionIs h).1, (p.positionIs h).2.locked, (p.positionIs h).2.fits⟩⟩

theorem yourFreeMoneyPays : YourFreeMoneyPays := by
  intro d ok
  have p := did ok
  have new := p.pflAfter ok
  have size : d.pfl.new.data.size = d.pfl.old.data.size := by
    rw [new]
    exact Words.put_size ..
  refine ⟨?_, ⟨p.isPortfolio.1, by rw [new], size⟩, fun j _ => ?_, ?_, ?_, size.trans p.isPortfolio.2.2.1,
    capital_marker new p.isPortfolio.2.2.1⟩
  · change Rec.Portfolio.readBytes d.pfl.new.data = _
    rw [new]
    exact capital_written p.isPortfolio.2.2.1
  · rw [new]
    exact capital_legs j
  · rw [new]
    exact p.isPortfolio.1
  · rw [new]
    exact p.isPortfolio.2.1

theorem tokensArrive : TokensArrive := by
  intro d ok funded
  have p := did ok
  have mint : d.dex.before.quoteMint = d.mint.key := p.linked.mintIs
  rw [mint]
  exact d.transferredFunded ok p.paid funded

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  have p := did ok
  exact ⟨p.only, p.called⟩

end Percolator.Core.Proofs.Withdraw
