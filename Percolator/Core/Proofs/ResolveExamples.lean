import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.OwnerExamples

/-! # Ops 16 and 17: one concrete accepted call each, so that no sentence about them is empty -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.ResolveExamples
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Proofs.OwnerExamples

/-- A record of the program `1`: these words of 8 bytes and these single bytes, the rest zero. -/
def record (k : Pubkey) (size : UInt64) (words : List (UInt64 × UInt64)) (single : List (UInt64 × UInt8)) : ChainAcct :=
  let all := words.flatMap fun (at_, w) => (u64ToLeBytes w).zipIdx.map fun (b, i) => (at_.toNat + i, b)
  ⟨k, key 1, 7, bytes size.toNat (single.map (fun (at_, b) => (at_.toNat, b)) ++ all), false⟩

/-! ### Op 16: a market that winds down, with nobody in it. A gain of 1 is owed and the pool is empty. -/
def winding : ChainAcct := record (key 11) Rec.Market.size
  [(0, Rec.Market.marker.toUInt64), (Rec.Market.totalPosPnlOff, 1)] [(Rec.Market.statusOff, STATUS_WINDDOWN)]
def resolveCall : Resolve.ResolveCall where
  c := chain [winding]
  pid := key 1
  sg := []
  ix := ByteArray.mk #[IxOp.resolveMarket]
  metas := [meta_ 11 true]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- For any call, so that Lean compares no concrete account. -/
theorem canResolve (d : Resolve.ResolveCall) (one : d.metas.length = 1) (size : d.ix.size = 1) (w : d.mkt.writable)
    (is : Audit.MarketAt d.mkt.old d.pid) (owed : d.mkt.before.totalPosPnl ≠ 0)
    (rest : d.mkt.before.status = STATUS_WINDDOWN ∧ d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 ∧
      d.mkt.before.rawBasisLong = 0 ∧ d.mkt.before.rawBasisShort = 0 ∧ d.mkt.before.activeLegs = 0)
    (later : d.mkt.before.windDownSlot < d.c.slot) : d.ok :=
  Resolve.resolve_works d ⟨one, size, w, is, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
    rest.2.2.2.2.2, later, fun zero => absurd zero owed⟩

theorem resolve_accepts : resolveCall.ok := by
  have owed : resolveCall.mkt.before.totalPosPnl ≠ 0 := by decide +kernel
  have writable : resolveCall.mkt.writable := by exact rfl
  have isMarket : Audit.MarketAt resolveCall.mkt.old resolveCall.pid := by
    unfold Audit.MarketAt IsRecord
    decide +kernel
  have rest : resolveCall.mkt.before.status = STATUS_WINDDOWN ∧ resolveCall.mkt.before.oiLong = 0 ∧
      resolveCall.mkt.before.oiShort = 0 ∧ resolveCall.mkt.before.rawBasisLong = 0 ∧
      resolveCall.mkt.before.rawBasisShort = 0 ∧ resolveCall.mkt.before.activeLegs = 0 := by decide +kernel
  exact canResolve resolveCall (by decide) (by decide) writable isMarket owed rest (by decide +kernel)

/-! ### Op 17: a gain of 5, for which the pool has 4. The owner gets 4. -/
def ended : ChainAcct := record (key 11) Rec.Market.size
  [(0, Rec.Market.marker.toUInt64), (Rec.Market.totalPosPnlOff, 5), (Rec.Market.realizedPoolOff, 4),
    (Rec.Market.resolvedNumOff, 4), (Rec.Market.resolvedDenOff, 5), (Rec.Market.crossMarginBufferAuthOff, 9)]
  [(Rec.Market.statusOff, STATUS_RESOLVED)]
def winner : ChainAcct := record (key 12) Rec.Portfolio.accountSize
  [(0, Rec.Portfolio.marker.toUInt64), (Rec.Portfolio.size + Rec.Leg.posPnlOff, 5),
    (Rec.Portfolio.size + Rec.Leg.marketOff, 11)]
  [(Rec.Portfolio.size + Rec.Leg.activeOff, 1), (Rec.Portfolio.size + Rec.Leg.sideOff, SIDE_FLAT)]
def claimCall : Resolve.ClaimCall where
  c := chain [ended, winner]
  pid := key 1
  sg := []
  ix := ByteArray.mk #[IxOp.claimResolved, 0]
  metas := [meta_ 11 true, meta_ 12 true]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem canClaim (d : Resolve.ClaimCall) (two : d.metas.length = 2) (apart : d.Distinct) (size : d.ix.size = 2)
    (w : d.mkt.writable ∧ d.pfl.writable) (is : Audit.MarketAt d.mkt.old d.pid ∧ Audit.PortfolioAt d.pfl.old d.pid)
    (rest : d.pfl.before.dex = d.mkt.before.dex ∧ d.mkt.before.status = STATUS_RESOLVED ∧ d.index < MAX_LEGS.toNat ∧
      d.leg.active ≠ 0 ∧ d.leg.market = d.mkt.key ∧ d.leg.side = SIDE_FLAT ∧ d.leg.rawBasis = 0 ∧
      d.leg.lockedMm = 0 ∧ d.pay ≤ d.mkt.before.realizedPool.toNat ∧ d.leg.posPnl ≤ d.mkt.before.totalPosPnl)
    (fits : Audit.Fits (d.pfl.before.capital.toNat + d.pay)) (room : Resolve.Room d.paid) : d.ok := by
  obtain ⟨a, b, c, e, f, g, h, i, j, k⟩ := rest
  exact Resolve.claim_works d ⟨two, apart, size, w.1, w.2, is.1, is.2, a, b, c, e, f, g, h, i, j, k, fits,
    fun _ => room⟩

theorem claim_accepts : claimCall.ok := by
  have apart : claimCall.Distinct := by
    unfold Attempt.Distinct
    decide +kernel
  have writable : claimCall.mkt.writable ∧ claimCall.pfl.writable :=
    ⟨by exact rfl, by exact rfl⟩
  have records : Audit.MarketAt claimCall.mkt.old claimCall.pid ∧
      Audit.PortfolioAt claimCall.pfl.old claimCall.pid := by
    unfold Audit.MarketAt Audit.PortfolioAt IsRecord
    decide +kernel
  have rest : claimCall.pfl.before.dex = claimCall.mkt.before.dex ∧
      claimCall.mkt.before.status = STATUS_RESOLVED ∧ claimCall.index < MAX_LEGS.toNat ∧ claimCall.leg.active ≠ 0 ∧
      claimCall.leg.market = claimCall.mkt.key ∧ claimCall.leg.side = SIDE_FLAT ∧ claimCall.leg.rawBasis = 0 ∧
      claimCall.leg.lockedMm = 0 ∧ claimCall.pay ≤ claimCall.mkt.before.realizedPool.toNat ∧
      claimCall.leg.posPnl ≤ claimCall.mkt.before.totalPosPnl := by decide +kernel
  have fits : Audit.Fits (claimCall.pfl.before.capital.toNat + claimCall.pay) := by
    unfold Audit.Fits
    decide +kernel
  exact canClaim claimCall (by decide) apart (by decide) writable records rest fits (by
    unfold Resolve.Room Audit.Fits
    decide +kernel)

/-- What `KeepsCovered` assumes: the accepted claim is on a market whose pool covers the gains that are left. -/
theorem claim_covered : claimCall.ok ∧ Resolve.Covered claimCall.mkt.before := by
  refine ⟨claim_accepts, ?_⟩
  unfold Resolve.Covered
  decide +kernel

theorem examples : Resolve.Examples := by
  have after := (Resolve.resolve_effect resolveCall resolve_accepts).1
  have owed : (Resolve.settled resolveCall.resolved).totalPosPnl ≠ 0 := by decide +kernel
  rw [← after] at owed
  exact ⟨⟨resolveCall, resolve_accepts, rfl, owed⟩, claimCall, claim_accepts, rfl, by decide +kernel⟩

end Percolator.Core.Proofs.ResolveExamples
