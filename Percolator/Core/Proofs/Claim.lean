import Percolator.Core.Proofs.Words
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.Program

/-!
# Percolator.Core.Proofs.Claim

Proofs of the Op 17 promises of `Percolator.Core.Audit.Resolve`.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Resolve
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Impl.Resolve Percolator.Core.Impl.Claim

theorem claimEntry_eq : claimEntry =
    exactly Impl.Claim.Claim.count (Handler.entry claim LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_claim : Attempt.Routes Percolator.Core.program IxOp.claimResolved
    (exactly Impl.Claim.Claim.count (Handler.entry claim LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  claimEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

/-- What Op 17 reads for the place `j`. -/
def claimSeen (x : Query.Inputs (Fin Claim.count)) (j : UInt8) : Claim.Seen :=
  let m := Rec.Market.readBytes (x.acct Claim.mkt).data
  let p := Rec.Portfolio.readBytes (x.acct Claim.pfl).data
  let leg := Rec.Leg.readBytesAt (x.acct Claim.pfl).data (Rec.Portfolio.size + Rec.Leg.size * j.toUInt64)
  ⟨Rec.Portfolio.size + Rec.Leg.size * j.toUInt64, leg.posPnl, m.resolvedNum, m.resolvedDen, m.realizedPool,
    m.totalPosPnl, p.capital, m.crossMarginBuffer, m.bankruptcyBuffer, m.rewardAccrued,
    decide (m.crossMarginBufferAuth = Pubkey.zero), decide (m.bankruptcyBufferAuth = Pubkey.zero),
    decide (m.rewardRecipient = Pubkey.zero)⟩

/-- The checks of Op 17 on the place `j`. -/
def ClaimChecks (x : Query.Inputs (Fin Claim.count)) (j : UInt8) : Prop :=
  let m := Rec.Market.readBytes (x.acct Claim.mkt).data
  let leg := Rec.Leg.readBytesAt (x.acct Claim.pfl).data (Rec.Portfolio.size + Rec.Leg.size * j.toUInt64)
  j.toUInt64 < MAX_LEGS ∧ m.status = STATUS_RESOLVED ∧
  (Rec.Portfolio.readBytes (x.acct Claim.pfl).data).dex = m.dex ∧ leg.active ≠ 0 ∧ leg.market = x.key Claim.mkt ∧
  leg.side = SIDE_FLAT ∧ leg.rawBasis = 0 ∧ leg.lockedMm = 0

private theorem claim_reads_iff (now : UInt64) (x : Query.Inputs (Fin Claim.count)) (v : Claim.Seen) :
    (claim now).read.eval x = .ok v ↔ UInt64.ofNat x.ix.size = 2 ∧
      ClaimChecks x (byteArrayRead x.ix 1) ∧ v = claimSeen x (byteArrayRead x.ix 1) := by
  simp only [claim]
  reads_ok [Rec.Portfolio.q.dex, Rec.Market.q.dex, Rec.Market.q.status, Rec.Leg.qAt.active, Rec.Leg.qAt.market,
    Rec.Leg.qAt.side, Rec.Leg.qAt.rawBasis, Rec.Leg.qAt.lockedMm, Rec.Leg.qAt.posPnl, Rec.Market.q.resolvedNum,
    Rec.Market.q.resolvedDen, Rec.Market.q.realizedPool, Rec.Market.q.totalPosPnl, Rec.Portfolio.q.capital,
    Rec.Market.q.crossMarginBuffer, Rec.Market.q.bankruptcyBuffer, Rec.Market.q.rewardAccrued,
        Rec.Market.q.crossMarginBufferAuth,
    Rec.Market.q.bankruptcyBufferAuth, Rec.Market.q.rewardRecipient,
    DslPubkeyQuery.keyIsZero, Rec.Portfolio.placeOff]
  constructor
  · rintro ⟨len, bound, status, dex, active, market, ⟨⟨side, basis⟩, locked⟩, value⟩
    obtain ⟨_, _, _, _, _, _, _, value⟩ := value
    exact ⟨len, ⟨bound, status, dex, active, market, side, basis, locked⟩, value.symm⟩
  · rintro ⟨len, ⟨bound, status, dex, active, market, side, basis, locked⟩, rfl⟩
    exact ⟨len, bound, status, dex, active, market, ⟨⟨side, basis⟩, locked⟩, default, default, default, default,
      default, default, default, rfl⟩

/-- The place that Op 17 reads and clears is one of the eight. -/
theorem claim_place (now : UInt64) (x : Query.Inputs (Fin Claim.count)) (v : Claim.Seen)
    (read : (claim now).read.eval x = .ok v) :
    ∃ j : UInt8, j.toUInt64 < MAX_LEGS ∧ v.base = Rec.Portfolio.size + Rec.Leg.size * j.toUInt64 := by
  obtain ⟨_, checks, value⟩ := (claim_reads_iff now x v).mp read
  exact ⟨_, checks.1, by rw [value]; rfl⟩

theorem claim_base (j : UInt8) (base : UInt64) (bound : j.toUInt64 < MAX_LEGS)
    (eq : base = Rec.Portfolio.size + Rec.Leg.size * j.toUInt64) : base.toNat + 96 ≤ 904 := by
  have small : j.toUInt64.toNat < 8 := UInt64.lt_iff_toNat_lt.mp bound
  have header : Rec.Portfolio.size.toNat = 136 := rfl
  have each : Rec.Leg.size.toNat = 96 := rfl
  rw [eq, UInt64.toNat_add, UInt64.toNat_mul, header, each,
    Nat.mod_eq_of_lt (show 96 * j.toUInt64.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 136 + 96 * j.toUInt64.toNat < 2 ^ 64 by omega)]
  omega

theorem claim_safe (now : UInt64) : (claim now).toUpdateN.Safe := by
  refine (claim now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then Rec.Market.account { writable := true }
      else Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun x v slot n _ _ _ read _ i => ?_)
  · match i, j, ne with
    | 0, 1, _ => exact .inl (List.Mem.head _)
    | 1, 0, _ => exact .inr (List.Mem.head _)
    | 0, 0, ne => exact absurd rfl ne
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · have place := claim_place now x v read
    match i with
    | 0 => exact Rec.Market.set_fits _ _ (by decide)
    | 1 =>
      obtain ⟨j, bound, base⟩ := place
      change HandlerContract.Contract.Fits 904 (Rec.Portfolio.Put.writes (.capital n.capital)
        (Rec.Leg.initAt v.base ⟨0, 0, 0, 0, 0, Pubkey.zero, 0, 0, 0, 0, 0, 0⟩)).words
      have small := claim_base j v.base bound base
      intro w listed
      rcases List.mem_cons.mp listed with rfl | listed
      · exact show 104 + 8 ≤ 904 by decide
      · exact Rec.Leg.setAt_fits v.base _ 904 (by change v.base.toNat + 96 ≤ 904; omega)
          (by change v.base.toNat + 96 < 2 ^ 64; omega) w listed

theorem claim_bounded (now : UInt64) : (claim now).toUpdateN.Bounded := by
  refine (claim now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [claim, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 904 by decide⟩
  · have market : UInt64.ofNat (x.acct Impl.Claim.Claim.mkt).data.size = Rec.Market.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    have portfolio : UInt64.ofNat (x.acct Impl.Claim.Claim.pfl).data.size = 904 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 904 rfl
    simp only [claim]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals try
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.Claim.Claim.mkt).data.size).toNat
      rw [market]
      decide
    all_goals try
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.Claim.Claim.pfl).data.size).toNat
      rw [portfolio]
      decide
    all_goals try simp only [Rec.Leg.qAt.active, Rec.Leg.qAt.market, Rec.Leg.qAt.side, Rec.Leg.qAt.rawBasis,
      Rec.Leg.qAt.lockedMm, Rec.Leg.qAt.posPnl, placeAt]
    · show UInt64.toNat 1 + 1 ≤ x.ix.size
      have two : UInt64.toNat 2 = 2 := rfl
      have one : UInt64.toNat 1 = 1 := rfl
      omega
    all_goals
      have bound := Query.check_ok.mp ‹(check (decide (_ < MAX_LEGS)) _).eval x = _›
      have bound := of_decide_eq_true bound
      have at_ := claim_base _ _ bound rfl
    all_goals
      have inside : ∀ k : UInt64, k.toNat ≤ 88 → ∀ j : UInt64,
          (Rec.Portfolio.size + Rec.Leg.size * j).toNat + 96 ≤ 904 →
          (Rec.Portfolio.size + Rec.Leg.size * j + k).toNat = (Rec.Portfolio.size + Rec.Leg.size * j).toNat + k.toNat :=
        fun k small j room => by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have held : (UInt64.ofNat (x.acct Impl.Claim.Claim.pfl).data.size).toNat = 904 := by rw [portfolio]; rfl
    all_goals
      first
      | change Query.Fits x Impl.Claim.Claim.pfl (Rec.Portfolio.size + Rec.Leg.size * _) 1
      | change Query.Fits x Impl.Claim.Claim.pfl (Rec.Portfolio.size + Rec.Leg.size * _ + _) 32
      | change Query.Fits x Impl.Claim.Claim.pfl (Rec.Portfolio.size + Rec.Leg.size * _ + _) 1
      | change Query.Fits x Impl.Claim.Claim.pfl (Rec.Portfolio.size + Rec.Leg.size * _ + _) 8
    all_goals
      unfold Query.Fits AccountRegion.fits
      rw [held]
      try rw [inside _ (by decide) _ at_]
      try simp only [UInt64.reduceToNat]
      omega

/-- What Op 17 computes. -/
def paidOut (d : ClaimCall) : Impl.Claim.Paid :=
  ⟨d.mkt.before.totalPosPnl - d.leg.posPnl, d.pfl.before.capital + UInt64.ofNat d.pay,
    ⟨(settled d.paid).realizedPool, (settled d.paid).crossMarginBuffer, (settled d.paid).bankruptcyBuffer,
      (settled d.paid).rewardAccrued⟩⟩

theorem sub_ok (a b r : UInt64) : (Scalar.sub a b).eval = Except.ok r ↔ b ≤ a ∧ r = a - b := by
  show (if b ≤ a then Except.ok (a - b) else Except.error Err.arithmeticOverflow) = Except.ok r ↔ _
  split <;> rename_i fits <;> simp [fits, eq_comm]

theorem pay_ok (d : ClaimCall) (gain num den p : UInt64) (hg : gain = d.leg.posPnl)
    (hn : num = d.mkt.before.resolvedNum) (hd : den = d.mkt.before.resolvedDen) :
    (Scalar.mulDiv gain (if den == 0 then 0 else num) (if den == 0 then 1 else den)).eval = Except.ok p ↔
      d.pay < 2 ^ 64 ∧ p = UInt64.ofNat d.pay := by
  subst hg hn hd
  have value : d.leg.posPnl.toNat * (if d.mkt.before.resolvedDen == 0 then 0 else d.mkt.before.resolvedNum).toNat /
      (if d.mkt.before.resolvedDen == 0 then 1 else d.mkt.before.resolvedDen).toNat = d.pay := by
    unfold ClaimCall.pay
    by_cases zero : d.mkt.before.resolvedDen = 0 <;> simp [zero]
  have nonzero : (if d.mkt.before.resolvedDen == 0 then 1 else d.mkt.before.resolvedDen) ≠ 0 := by
    by_cases zero : d.mkt.before.resolvedDen = 0 <;> simp [zero]
  change (if _ ∧ _ then Except.ok _ else Except.error Err.arithmeticOverflow) = Except.ok p ↔ _
  rw [value]
  by_cases small : d.pay < 2 ^ 64
  · rw [ite_eq_left ⟨nonzero, small⟩]
    simp [small, eq_comm]
  · rw [ite_eq_right fun h => small h.2]
    simp [small]

theorem claim_compute (d : ClaimCall) (n : Impl.Claim.Paid) (slot : UInt64) :
    ((claim d.c.slot).compute (claimSeen d.inputs (byteArrayRead d.ix 1)) slot).eval = .ok n ↔
      (d.pay ≤ d.mkt.before.realizedPool.toNat ∧ d.leg.posPnl ≤ d.mkt.before.totalPosPnl ∧
        d.pfl.before.capital.toNat + d.pay < 2 ^ 64 ∧ (d.paid.totalPosPnl = 0 → Room d.paid)) ∧
      n = paidOut d := by
  have small := d.mkt.before.realizedPool.toNat_lt
  have positionIn : Rec.Leg.readBytesAt d.pfl.old.data
      (Rec.Portfolio.size + Rec.Leg.size * (byteArrayRead d.ix 1).toUInt64) = d.leg := by
    unfold ClaimCall.leg ClaimCall.index
    rw [Percolator.Core.Proofs.Words.positionIn_at _ (UInt8.toNat_lt _), Rec.Portfolio.placeOff, show UInt64.ofNat
      (byteArrayRead d.ix 1).toNat = (byteArrayRead d.ix 1).toUInt64 from
      UInt64.toNat_inj.mp (by simp)]
  simp only [claim, claimSeen, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  change (∃ pay, (Scalar.mulDiv (Rec.Leg.readBytesAt d.pfl.old.data
      (Rec.Portfolio.size + Rec.Leg.size * (byteArrayRead d.ix 1).toUInt64)).posPnl
      (if d.mkt.before.resolvedDen == 0 then 0 else d.mkt.before.resolvedNum)
      (if d.mkt.before.resolvedDen == 0 then 1 else d.mkt.before.resolvedDen)).eval = .ok pay ∧
    ∃ u, (Scalar.require (decide (pay ≤ d.mkt.before.realizedPool)) PErr.insufficientFunds).eval = .ok u ∧
    ∃ gains, (Scalar.sub d.mkt.before.totalPosPnl (Rec.Leg.readBytesAt d.pfl.old.data
      (Rec.Portfolio.size + Rec.Leg.size * (byteArrayRead d.ix 1).toUInt64)).posPnl).eval = .ok gains ∧
    ∃ capital, (Scalar.add d.pfl.before.capital pay).eval = .ok capital ∧
    ∃ home, (Impl.handOn gains (d.mkt.before.realizedPool - pay) d.mkt.before.crossMarginBuffer
        d.mkt.before.bankruptcyBuffer
      d.mkt.before.rewardAccrued (!decide (d.mkt.before.crossMarginBufferAuth = Pubkey.zero))
      (decide (d.mkt.before.bankruptcyBufferAuth = Pubkey.zero))
      (!decide (d.mkt.before.rewardRecipient = Pubkey.zero))).eval = .ok home ∧
    (⟨gains, capital, home⟩ : Impl.Claim.Paid) = n) ↔ _
  rw [positionIn]
  have fits : d.pay ≤ d.mkt.before.realizedPool.toNat → d.pay < 2 ^ 64 := fun le => Nat.lt_of_le_of_lt le small
  have value : d.pay < 2 ^ 64 → (UInt64.ofNat d.pay).toNat = d.pay := fun h => UInt64.toNat_ofNat_of_lt' h
  have under : d.pay < 2 ^ 64 →
      (UInt64.ofNat d.pay ≤ d.mkt.before.realizedPool ↔ d.pay ≤ d.mkt.before.realizedPool.toNat) := fun h => by
    rw [UInt64.le_iff_toNat_le, value h]
  have paid : ∀ home, (Impl.handOn (d.mkt.before.totalPosPnl - d.leg.posPnl)
      (d.mkt.before.realizedPool - UInt64.ofNat d.pay) d.mkt.before.crossMarginBuffer d.mkt.before.bankruptcyBuffer
      d.mkt.before.rewardAccrued (!decide (d.mkt.before.crossMarginBufferAuth = Pubkey.zero))
      (decide (d.mkt.before.bankruptcyBufferAuth = Pubkey.zero))
      (!decide (d.mkt.before.rewardRecipient = Pubkey.zero))).eval = .ok home ↔
      (d.paid.totalPosPnl = 0 → Room d.paid) ∧ home = ⟨(settled d.paid).realizedPool,
          (settled d.paid).crossMarginBuffer,
        (settled d.paid).bankruptcyBuffer, (settled d.paid).rewardAccrued⟩ := fun home => handOn_ok d.paid home
  constructor
  · rintro ⟨pay, pays, u, covered, gains, subbed, capital, added, home, homed, eq⟩
    obtain ⟨small', rfl⟩ := (pay_ok d _ _ _ pay rfl rfl rfl).mp pays
    have covered := of_decide_eq_true (Scalar.eval_ok_require.mp covered)
    obtain ⟨enough, rfl⟩ := (sub_ok _ _ _).mp subbed
    obtain ⟨room, rfl⟩ := (add_ok _ _ _).mp added
    obtain ⟨homeRoom, rfl⟩ := (paid home).mp homed
    exact ⟨⟨(under small').mp covered, enough, value small' ▸ room, homeRoom⟩, eq.symm⟩
  · rintro ⟨⟨covered, enough, room, homeRoom⟩, rfl⟩
    have small' := fits covered
    refine ⟨UInt64.ofNat d.pay, (pay_ok d _ _ _ _ rfl rfl rfl).mpr ⟨small', rfl⟩, (), ?_,
      _, (sub_ok _ _ _).mpr ⟨enough, rfl⟩, _, (add_ok _ _ _).mpr ⟨?_, rfl⟩, _, (paid _).mpr ⟨homeRoom, rfl⟩, rfl⟩
    · exact Scalar.eval_ok_require.mpr (decide_eq_true ((under small').mpr covered))
    · rw [value small']
      exact room

theorem claim_meets_iff (d : ClaimCall) : d.Meets (claim d.c.slot) ↔
    d.metas.length = 2 ∧ d.Distinct ∧
    ((d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧ d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid) ∧
    UInt64.ofNat d.ix.size = 2 ∧ ClaimChecks d.inputs (byteArrayRead d.ix 1) ∧
    d.pay ≤ d.mkt.before.realizedPool.toNat ∧ d.leg.posPnl ≤ d.mkt.before.totalPosPnl ∧
    d.pfl.before.capital.toNat + d.pay < 2 ^ 64 ∧ (d.paid.totalPosPnl = 0 → Room d.paid) := by
  have specs : (∀ p ∈ (claim d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧ d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid := by
    spec_facts [claim, Rec.Market.account, Rec.Market.accountOf, Rec.Portfolio.accountOf]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, w, read, done⟩
    obtain ⟨len, checks, value⟩ := (claim_reads_iff _ _ v).mp read
    rw [value] at done
    obtain ⟨⟨a, b, c, room⟩, _⟩ := (claim_compute d w _).mp done
    exact ⟨count, distinct, specs.mp sat, len, checks, a, b, c, room⟩
  · rintro ⟨count, distinct, sat, len, checks, a, b, c, room⟩
    have read := (claim_reads_iff d.c.slot d.inputs (claimSeen d.inputs (byteArrayRead d.ix 1))).mpr
      ⟨len, checks, rfl⟩
    exact ⟨count, distinct, specs.mpr sat, _, _, read, (claim_compute d (paidOut d) _).mpr ⟨⟨a, b, c, room⟩, rfl⟩⟩

theorem claim_met (d : ClaimCall) (ok : d.ok) : d.Meets (claim d.c.slot) :=
  d.met_routed claim routes_claim (claim_safe _) (claim_bounded _) ok

theorem claim_index (d : ClaimCall) : d.index < MAX_LEGS.toNat ↔ (byteArrayRead d.ix 1).toUInt64 < MAX_LEGS := by
  have same : (byteArrayRead d.ix 1).toUInt64.toNat = d.index := by simp [ClaimCall.index]
  rw [UInt64.lt_iff_toNat_lt, same]

theorem claim_leg (d : ClaimCall) : Rec.Leg.readBytesAt (d.inputs.acct Impl.Claim.Claim.pfl).data
    (Rec.Portfolio.size + Rec.Leg.size * (byteArrayRead d.ix 1).toUInt64) = d.leg := by
  unfold ClaimCall.leg ClaimCall.index
  rw [Percolator.Core.Proofs.Words.positionIn_at _ (UInt8.toNat_lt _), Rec.Portfolio.placeOff, show UInt64.ofNat
    (byteArrayRead d.ix 1).toNat = (byteArrayRead d.ix 1).toUInt64 from
    UInt64.toNat_inj.mp (by simp)]
  rfl

theorem claim_checks (d : ClaimCall) : ClaimChecks d.inputs (byteArrayRead d.ix 1) ↔
    d.index < MAX_LEGS.toNat ∧ d.mkt.before.status = STATUS_RESOLVED ∧ d.pfl.before.dex = d.mkt.before.dex ∧
    d.leg.active ≠ 0 ∧ d.leg.market = d.mkt.key ∧ d.leg.side = SIDE_FLAT ∧ d.leg.rawBasis = 0 ∧
    d.leg.lockedMm = 0 := by
  unfold ClaimChecks
  simp only [claim_leg, claim_index]
  exact Iff.rfl

theorem claim_onlyIf : ClaimCall.OnlyIf := by
  intro d ok
  obtain ⟨count, distinct, ⟨⟨wm, rm⟩, wp, rp⟩, len, checks, a, b, c, room⟩ :=
    (claim_meets_iff d).mp (claim_met d ok)
  obtain ⟨index, status, dex, active, market, side, basis, locked⟩ := (claim_checks d).mp checks
  exact ⟨count, distinct, (d.ix_size_iff 2 (by decide)).mp len, wm, wp, rm, rp, dex, status, index, active, market,
    side, basis, locked, a, b, c, room⟩

theorem claim_works : ClaimCall.Works := by
  intro d ⟨count, distinct, two, wm, wp, rm, rp, dex, status, index, active, market, side, basis, locked, a, b, c, room⟩
  refine d.meets_routed claim routes_claim (claim_safe _) (claim_bounded _) (fun _ _ _ => rfl)
    (fun p listed => ?_) (show UInt64.toNat 2 ≤ d.ix.size by rw [two]; decide) ?_
  · simp only [claim, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl <;> decide
  · exact (claim_meets_iff d).mpr ⟨count, distinct, ⟨⟨wm, rm⟩, wp, rp⟩, (d.ix_size_iff 2 (by decide)).mpr two,
      (claim_checks d).mpr ⟨index, status, dex, active, market, side, basis, locked⟩, a, b, c, room⟩

/-- Whoever has a gain gets it: in a covered market the pool holds every pay. -/
theorem claim_poolCovers : ∀ (m : Rec.Market) (gain : UInt64), Covered m → gain ≤ m.totalPosPnl →
    m.resolvedDen ≠ 0 → gain.toNat * m.resolvedNum.toNat / m.resolvedDen.toNat ≤ m.realizedPool.toNat := by
  intro m gain ⟨covered, _⟩ le den
  have zero : m.resolvedDen.toNat ≠ 0 := fun h => den (UInt64.toNat_inj.mp h)
  refine Nat.div_le_of_le_mul ?_
  calc gain.toNat * m.resolvedNum.toNat ≤ m.totalPosPnl.toNat * m.resolvedNum.toNat :=
        Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp le)
    _ ≤ m.realizedPool.toNat * m.resolvedDen.toNat := covered
    _ = m.resolvedDen.toNat * m.realizedPool.toNat := Nat.mul_comm _ _

/-- The market sums that Op 17 writes. -/
theorem claim_market_written (m : Rec.Market) :
    ([Rec.Market.Put.realizedPool (settled m).realizedPool, .totalPosPnl m.totalPosPnl,
      .crossMarginBuffer (settled m).crossMarginBuffer, .bankruptcyBuffer (settled m).bankruptcyBuffer,
      .rewardAccrued (settled m).rewardAccrued].foldl (fun x q => Rec.Market.Put.apply q x) m) = settled m := by
  unfold settled Percolator.Core.Audit.Resolve.handOn
  cases m
  simp only [List.foldl_cons, List.foldl_nil, Rec.Market.Put.apply]
  split
  · split <;> rfl
  · rfl

/-- What the two writes of Op 17 leave in the portfolio. -/
theorem claim_portfolio_written (data : ByteArray) (size : data.size = 904) (base capital : UInt64)
    (low : 136 ≤ base.toNat) (high : base.toNat + 96 ≤ 904) :
    let new := DslLifecycle.applyWordsBytes data
      (Rec.Portfolio.Put.writes (.capital capital) (Rec.Leg.initAt base noPosition)).words
    new.size = 904 ∧ Rec.Portfolio.readBytes new = { Rec.Portfolio.readBytes data with capital := capital } ∧
    Rec.Leg.readBytesAt new base = noPosition ∧
    (∀ j : UInt64, 136 ≤ j.toNat → j.toNat + 96 ≤ 904 → j.toNat + 96 ≤ base.toNat ∨ base.toNat + 96 ≤ j.toNat →
      Rec.Leg.readBytesAt new j = Rec.Leg.readBytesAt data j) ∧
    (byteArrayReadU32 data 0 = Rec.Portfolio.marker → byteArrayReadU32 new 0 = Rec.Portfolio.marker) := by
  intro new
  have words : (Rec.Portfolio.Put.writes (.capital capital) (Rec.Leg.initAt base noPosition)).words =
      (Rec.Portfolio.set [.capital capital]).words ++ (Rec.Leg.initAt base noPosition).words := rfl
  have split : new = DslLifecycle.applyWordsBytes
      (DslLifecycle.applyWordsBytes data (Rec.Portfolio.set [.capital capital]).words)
      (Rec.Leg.initAt base noPosition).words := by
    simp only [new, words, DslLifecycle.applyWordsBytes_append]
  have setSize : (DslLifecycle.applyWordsBytes data (Rec.Portfolio.set [.capital capital]).words).size = 904 := by
    rw [DslLifecycle.applyWordsBytes_size, size]
  have room : base.toNat + 96 < 2 ^ 64 := by omega
  have miss : ∀ j n : Nat, j + n ≤ base.toNat ∨ base.toNat + 96 ≤ j →
      TypedRecord.Miss (Rec.Leg.initAt base noPosition).words j n := fun j n out =>
    Rec.Leg.setAt_miss base _ j n room out
  refine ⟨?_, ?_, ?_, fun j low' high' apart => ?_, fun marker => ?_⟩
  · rw [split, DslLifecycle.applyWordsBytes_size, setSize]
  · rw [split]
    refine (Rec.Portfolio.readBytesAt_outside _ 0 _ (by decide) (miss 0 136 (.inl (by omega)))).trans ?_
    exact Rec.Portfolio.readBytes_set data _ (by omega)
  · rw [split]
    exact Rec.Leg.readBytesAt_initAt _ base _ (by omega) (by omega)
  · rw [split, Rec.Leg.readBytesAt_outside _ j _ (by omega) (miss _ _ apart)]
    exact Rec.Leg.readBytesAt_outside _ j _ (by omega) (Rec.Portfolio.set_miss _ _ _ low')
  · rw [split, TypedRecord.read32_miss _ _ _ (miss 0 4 (.inl (by omega)))]
    exact Rec.Portfolio.set_marker data _ (by omega) marker

theorem claim_place_toNat (j : Nat) (small : j < 8) :
    (Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat j).toNat = 136 + 96 * j := by
  have header : Rec.Portfolio.size.toNat = 136 := rfl
  have each : Rec.Leg.size.toNat = 96 := rfl
  have this : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)
  rw [UInt64.toNat_add, UInt64.toNat_mul, header, each, this,
    Nat.mod_eq_of_lt (show 96 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 136 + 96 * j < 2 ^ 64 by omega)]

/-- Everything a successful Op 17 leaves behind. -/
theorem claim_effect : ClaimCall.Effect := by
  intro d ok
  have met := claim_met d ok
  obtain ⟨_, _, ⟨⟨_, rm⟩, _, rp⟩, _, checks, covered, _, _, _⟩ := (claim_meets_iff d).mp met
  have index := ((claim_checks d).mp checks).1
  have ran := d.ran_routed routes_claim ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨count, v, w, saw, _, read, computed, _, _, wrote⟩ := Handler.ran_quiet claim (claim_safe _)
    (claim_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 2 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : ∀ i, d.key i = (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 count) 2).key i :=
    fun i => key i
  have value : v = claimSeen d.inputs (byteArrayRead d.ix 1) := ((claim_reads_iff _ _ v).mp read).2.2
  subst value
  obtain ⟨_, home⟩ := (claim_compute d w _).mp computed
  subst home
  obtain ⟨liveM, ownedM, sizeM, markerM⟩ := rm
  obtain ⟨liveP, ownedP, sizeP, markerP⟩ := rp
  have sizeM' : d.mkt.old.data.size = Rec.Market.size.toNat := sizeM
  have sizeP' : d.pfl.old.data.size = 904 := sizeP
  have listed : ∀ i : Fin 2, (d.key ((claim d.c.slot).targets i),
      ((claim d.c.slot).fields i (claimSeen d.inputs (byteArrayRead d.ix 1)) d.c.slot (paidOut d)).words) ∈
      List.ofFn (fun i : Fin 2 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 count) 2).key
          ((claim d.c.slot).targets i),
          ((claim d.c.slot).fields i (claimSeen d.inputs (byteArrayRead d.ix 1)) d.c.slot (paidOut d)).words)) := by
    intro i
    rw [target]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have mktData : d.mkt.new = _ := d.newData ok wrote (listed 0) (List.not_mem_nil) liveM Rec.Market.readBytes
  have pflData : d.pfl.new = _ := d.newData ok wrote (listed 1) (List.not_mem_nil) liveP Rec.Portfolio.readBytes
  have newM := (congrArg ChainAcct.data mktData).trans (TypedRecord.afterWrites_eq _ _)
  have newP := (congrArg ChainAcct.data pflData).trans (TypedRecord.afterWrites_eq _ _)
  replace newM : d.mkt.new.data = DslLifecycle.applyWordsBytes d.mkt.old.data (Rec.Market.set
      [.realizedPool (settled d.paid).realizedPool, .totalPosPnl d.paid.totalPosPnl,
        .crossMarginBuffer (settled d.paid).crossMarginBuffer, .bankruptcyBuffer (settled d.paid).bankruptcyBuffer,
        .rewardAccrued (settled d.paid).rewardAccrued]).words := newM
  have baseEq : (claimSeen d.inputs (byteArrayRead d.ix 1)).base =
      Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat d.index := by
    change Rec.Portfolio.size + Rec.Leg.size * (byteArrayRead d.ix 1).toUInt64 = _
    rw [show UInt64.ofNat d.index = (byteArrayRead d.ix 1).toUInt64 from
      UInt64.toNat_inj.mp (by simp [ClaimCall.index])]
  replace newP : d.pfl.new.data = DslLifecycle.applyWordsBytes d.pfl.old.data
      (Rec.Portfolio.Put.writes (.capital (d.pfl.before.capital + UInt64.ofNat d.pay))
        (Rec.Leg.initAt (Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat d.index) noPosition)).words := by
    rw [← baseEq]
    exact newP
  have small : d.index < 8 := index
  have at_ := claim_place_toNat d.index small
  obtain ⟨psize, header, emptied, others, pmarker⟩ := claim_portfolio_written d.pfl.old.data sizeP'
    (Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat d.index) (d.pfl.before.capital + UInt64.ofNat d.pay)
    (by omega) (by omega)
  have big : Rec.Market.size.toNat ≤ d.mkt.old.data.size := by omega
  refine ⟨?_, ?_, ?_, fun j jsmall ne => ?_, d.onlyData ok wrote (listed 0) (List.not_mem_nil) liveM _,
    d.onlyData ok wrote (listed 1) (List.not_mem_nil) liveP _, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change Rec.Portfolio.readBytes d.pfl.new.data = _
    rw [newP]
    exact header
  · change Rec.Market.readBytes d.mkt.new.data = _
    rw [newM, Rec.Market.readBytes_set d.mkt.old.data _ big]
    exact claim_market_written d.paid
  · rw [Percolator.Core.Proofs.Words.positionIn_at _ (Nat.lt_trans small (by decide)), newP]
    exact emptied
  · have jsmall : j < 8 := jsmall
    rw [Percolator.Core.Proofs.Words.positionIn_at _ (Nat.lt_trans jsmall (by decide)),
      Percolator.Core.Proofs.Words.positionIn_at _ (Nat.lt_trans jsmall (by decide)),
      newP]
    have at_j := claim_place_toNat j jsmall
    change (Rec.Portfolio.placeOff (UInt64.ofNat j)).toNat = _ at at_j
    exact others _ (by omega) (by omega) (by omega)
  · change d.mkt.new.lamports ≠ 0
    rw [mktData]
    exact liveM
  · rw [mktData]
    exact ownedM
  · rw [newM, DslLifecycle.applyWordsBytes_size]
    exact sizeM
  · rw [newM]
    exact Rec.Market.set_marker _ _ big markerM
  · change d.pfl.new.lamports ≠ 0
    rw [pflData]
    exact liveP
  · rw [pflData]
    exact ownedP
  · rw [newP]
    exact psize
  · rw [newP]
    exact pmarker markerP
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key Impl.Claim.Claim.mkt, d.key Impl.Claim.Claim.pfl]
    match i with
    | 0 =>
      rw [target]
      exact List.mem_cons_self
    | 1 =>
      rw [target Impl.Claim.Claim.pfl]
      exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

theorem claim_keepsCovered : ∀ d : ClaimCall, d.ok → Covered d.mkt.before → Covered d.mkt.after := by
  intro d ok ⟨covered, ratio⟩
  rw [(claim_effect d ok).2.1]
  have allowed := claim_onlyIf d ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enough, gains, _, _⟩ := allowed
  have small := d.mkt.before.realizedPool.toNat_lt
  have value : (UInt64.ofNat d.pay).toNat = d.pay := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt enough small)
  have left : d.paid.totalPosPnl.toNat = d.mkt.before.totalPosPnl.toNat - d.leg.posPnl.toNat :=
    UInt64.toNat_sub_of_le _ _ gains
  have pool : d.paid.realizedPool.toNat = d.mkt.before.realizedPool.toNat - d.pay := by
    change (d.mkt.before.realizedPool - UInt64.ofNat d.pay).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), value]
  have rounded : d.pay * d.mkt.before.resolvedDen.toNat ≤
      d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat := by
    unfold ClaimCall.pay
    split
    · simp
    · exact Nat.div_mul_le_self _ _
  have paid : Covered d.paid := by
    refine ⟨?_, ratio⟩
    change d.paid.totalPosPnl.toNat * d.mkt.before.resolvedNum.toNat ≤
      d.paid.realizedPool.toNat * d.mkt.before.resolvedDen.toNat
    rw [left, pool, Nat.sub_mul, Nat.sub_mul]
    by_cases zero : d.mkt.before.resolvedDen = 0
    · have num : d.mkt.before.resolvedNum = 0 := UInt64.le_antisymm (zero ▸ ratio) (by simp)
      simp [num]
    · have pay : d.pay = d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat := by
        unfold ClaimCall.pay
        rw [ite_eq_right zero]
      omega
  unfold settled
  split
  · rename_i done
    refine ⟨?_, ?_⟩
    · have none : (Percolator.Core.Audit.Resolve.handOn d.paid).totalPosPnl = 0 := by
        unfold Percolator.Core.Audit.Resolve.handOn
        split <;> exact done
      rw [none]
      simp
    · have same : (Percolator.Core.Audit.Resolve.handOn d.paid).resolvedNum = d.mkt.before.resolvedNum ∧
          (Percolator.Core.Audit.Resolve.handOn d.paid).resolvedDen = d.mkt.before.resolvedDen := by
        unfold Percolator.Core.Audit.Resolve.handOn
        split <;> exact ⟨rfl, rfl⟩
      rw [same.1, same.2]
      exact ratio
  · exact paid

theorem claim_money :
    ∀ d : ClaimCall, d.ok →
    ∀ vault, MoneyBooked d.pid d.mkt.before.dex vault [d.mkt.key, d.pfl.key] d.c d.after := by
  intro d ok vault
  obtain ⟨pflAfter, mktAfter, _, _, mktData, pflData, mktRec, pflRec, only⟩ := claim_effect d ok
  obtain ⟨_, distinct, _, _, _, rm, rp, dex, _, _, _, _, _, _, _, enough, _, room, homeRoom⟩ := claim_onlyIf d ok
  have apart : d.mkt.key ≠ d.pfl.key := by
    have count := (claim_onlyIf d ok).1
    exact d.apart_of_distinct (i := Impl.Claim.Claim.mkt) (j := Impl.Claim.Claim.pfl) count distinct
      (by change (0 : Fin 2) ≠ 1; decide)
  have small := d.mkt.before.realizedPool.toNat_lt
  have value : (UInt64.ofNat d.pay).toNat = d.pay := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt enough small)
  obtain ⟨_, mOwned, mSize, mMarker⟩ := mktRec
  obtain ⟨_, pOwned, pSize, pMarker⟩ := pflRec
  obtain ⟨_, mOwned0, mSize0, mMarker0⟩ := rm
  obtain ⟨_, pOwned0, pSize0, pMarker0⟩ := rp
  -- the two records after
  have m1 : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = settled d.paid := mktAfter
  have p1 : Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data =
      { d.pfl.before with capital := d.pfl.before.capital + UInt64.ofNat d.pay } := pflAfter
  have m0 : Rec.Market.readBytes (d.c.acctOrEmpty d.mkt.key).data = d.mkt.before := rfl
  have p0 : Rec.Portfolio.readBytes (d.c.acctOrEmpty d.pfl.key).data = d.pfl.before := rfl
  have kept : (settled d.paid).dex = d.mkt.before.dex ∧ (settled d.paid).oracleAuth = d.mkt.before.oracleAuth := by
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  -- the money
  have market : owedBy d.after d.pid d.mkt.before.dex d.mkt.key + d.pay =
      owedBy d.c d.pid d.mkt.before.dex d.mkt.key := by
    have is0 : MarketOf d.c d.pid d.mkt.before.dex d.mkt.key := ⟨mOwned0, mSize0, mMarker0, rfl⟩
    have is1 : MarketOf d.after d.pid d.mkt.before.dex d.mkt.key := by
      refine ⟨mOwned, mSize, mMarker, ?_⟩
      change (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).dex = _
      rw [m1]
      exact kept.1
    unfold owedBy
    simp only [ite_eq_left is0, ite_eq_left is1]
    have sum := settled_sum d.paid homeRoom
    have pool : d.paid.realizedPool.toNat = d.mkt.before.realizedPool.toNat - d.pay := by
      change (d.mkt.before.realizedPool - UInt64.ofNat d.pay).toNat = _
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), value]
    rw [← m1] at sum
    have same : d.paid.crossMarginBuffer = d.mkt.before.crossMarginBuffer ∧
        d.paid.rewardAccrued = d.mkt.before.rewardAccrued ∧
        d.paid.bankruptcyBuffer = d.mkt.before.bankruptcyBuffer := ⟨rfl, rfl, rfl⟩
    rw [pool, same.1, same.2.1, same.2.2] at sum
    change (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).realizedPool.toNat +
      (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).crossMarginBuffer.toNat +
      (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).rewardAccrued.toNat +
      (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).bankruptcyBuffer.toNat + d.pay =
      d.mkt.before.realizedPool.toNat + d.mkt.before.crossMarginBuffer.toNat + d.mkt.before.rewardAccrued.toNat +
        d.mkt.before.bankruptcyBuffer.toNat
    omega
  have portfolio : owedBy d.after d.pid d.mkt.before.dex d.pfl.key =
      owedBy d.c d.pid d.mkt.before.dex d.pfl.key + d.pay := by
    have is0 : PortfolioOf d.c d.pid d.mkt.before.dex d.pfl.key := ⟨pOwned0, pSize0, pMarker0, dex⟩
    have is1 : PortfolioOf d.after d.pid d.mkt.before.dex d.pfl.key := by
      refine ⟨pOwned, pSize, pMarker, ?_⟩
      change (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).dex = _
      rw [p1]
      exact dex
    have not0 : ¬ MarketOf d.c d.pid d.mkt.before.dex d.pfl.key := fun m => by
      exact absurd (m.2.1.symm.trans pSize0) (by decide)
    have not1 : ¬ MarketOf d.after d.pid d.mkt.before.dex d.pfl.key := fun m => by
      exact absurd (m.2.1.symm.trans pSize) (by decide)
    unfold owedBy
    simp only [ite_eq_right not0, ite_eq_right not1, ite_eq_left is0, ite_eq_left is1]
    change (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).capital.toNat +
      (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalLockedMm.toNat =
      d.pfl.before.capital.toNat + d.pfl.before.totalLockedMm.toNat + d.pay
    rw [p1]
    change (d.pfl.before.capital + UInt64.ofNat d.pay).toNat + d.pfl.before.totalLockedMm.toNat = _
    rw [toNat_add_of _ _ (by rw [value]; exact room), value]
    omega
  -- the tokens
  have other : ∀ k, k ≠ d.mkt.key → k ≠ d.pfl.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k a b =>
    d.after_of_onlyChanges ok only (by simp [a, b])
  have token : tokens d.after vault = tokens d.c vault := by
    by_cases atM : vault = d.mkt.key
    · subst atM
      have amount : (d.after.acctOrEmpty d.mkt.key).splAmount = (d.c.acctOrEmpty d.mkt.key).splAmount := by
        have key := congrArg Rec.Market.oracleAuth m1
        rw [kept.2] at key
        exact congrArg Pubkey.w2 key
      unfold tokens
      simp only [show (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner from
        mOwned.trans mOwned0.symm, amount]
    · by_cases atP : vault = d.pfl.key
      · subst atP
        have amount : (d.after.acctOrEmpty d.pfl.key).splAmount = (d.c.acctOrEmpty d.pfl.key).splAmount := by
          exact congrArg Pubkey.w3 (congrArg Rec.Portfolio.owner p1)
        unfold tokens
        simp only [show (d.after.acctOrEmpty d.pfl.key).owner = (d.c.acctOrEmpty d.pfl.key).owner from
          pOwned.trans pOwned0.symm, amount]
      · unfold tokens
        rw [other vault atM atP]
  refine ⟨?_, fun k out => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, token]
    omega
  · have a : k ≠ d.mkt.key := fun h => out (h ▸ List.mem_cons_self)
    have b : k ≠ d.pfl.key := fun h => out (h ▸ List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have h := other k a b
    have m : MarketOf d.after d.pid d.mkt.before.dex k = MarketOf d.c d.pid d.mkt.before.dex k := by
      unfold MarketOf marketAt
      rw [h]
    have p : PortfolioOf d.after d.pid d.mkt.before.dex k = PortfolioOf d.c d.pid d.mkt.before.dex k := by
      unfold PortfolioOf portfolioAt
      rw [h]
    unfold owedBy
    simp only [marketAt, portfolioAt, h, m, p]

end Percolator.Core.Audit.Resolve
