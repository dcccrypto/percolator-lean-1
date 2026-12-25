import Percolator.Core.Proofs.PriceAnswers
import Percolator.Oracles.Proofs.EwmaRuns

/-!
# Percolator.Oracles.Proofs.EwmaCrankReal

An EWMA oracle's crank with the real Core: that Core accepts the price is Core's own promise
(`Core.Proofs.PriceAnswers`), used on chains that the oracle is cranked on.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankReal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.OracleAdapter Percolator.Oracles.Abi
open Percolator.Core.Audit.Cranks (Price)
open Percolator.Core.Audit.PriceAnswers
open Percolator.Oracles.Audit Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Audit.AdapterRead (Young)
open Percolator.Oracles.Proofs.EwmaRuns

/-! ### A chain on which all of this holds -/

/-- A market of Core at the address that the oracle names, with nobody in it. Its price key is the oracle's
address. -/
def coreMarket (mark : UInt64) : ChainAcct :=
  ⟨ewoMktKey, ewoPercKey, 1_000_000, ⟨⟨(List.range Percolator.Rec.Market.size.toNat).map fun i =>
    ([(0, u32ToLeBytes MAGIC_MARKET), (48, pubkeyToBytes ewoPdaKey),
      (Percolator.Rec.Market.markPriceOff.toNat, u64ToLeBytes mark),
      (Percolator.Rec.Market.maxStalenessOff.toNat, u64ToLeBytes 1000),
      (Percolator.Rec.Market.maxMoveBpsOff.toNat, u64ToLeBytes 100),
      (Percolator.Rec.Market.kLongOff.toNat, u64ToLeBytes K_ZERO),
      (Percolator.Rec.Market.kShortOff.toNat, u64ToLeBytes K_ZERO),
      (Percolator.Rec.Market.marketIdOff.toNat, u64ToLeBytes 1),
      (Percolator.Rec.Market.insuranceAuthOff.toNat, pubkeyToBytes ewoPdaKey),
      (Percolator.Rec.Market.premiumEwmaOff.toNat, u64ToLeBytes PREM_ZERO),
      (Percolator.Rec.Market.fundingOwedOff.toNat, u64ToLeBytes PREM_ZERO)].findSome?
        fun f => if f.1 ≤ i then f.2[i - f.1]? else none).getD 0⟩⟩, false⟩

def chainOf (oracle market : ChainAcct) : Chain :=
  mkChain
    [ (ewoCfgKey,  oracle),
      (ewoMktKey,  market),
      (ewoLiveKey, mkEwoFeedAcct 110_000 10 210),
      (ewoPdaKey,  ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩),
      (ewoPercKey, ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩) ]
    220

/-- An oracle with a Custom feed that was published ten slots ago. -/
def liveOracle : ChainAcct :=
  let made := mkInitEwmaAcct 100 500 0
  { made with data := patchBytes made.data Rec.Oracle.marketIdOff.toNat (u64ToLeBytes 1) }

def priceCall (c : Chain) (o : CrankOut)
    (fits : AgaveTxBounds c (metasOf (asked ewoMktKey ewoPdaKey)) [ewoPdaKey] ⟨(request o).toArray⟩)
    (op : 0 < (request o).toArray.size ∧ byteArrayRead ⟨(request o).toArray⟩ 0 = IxOp.updateOracle) : Price where
  c := c
  pid := ewoPercKey
  sg := [ewoPdaKey]
  ix := ⟨(request o).toArray⟩
  metas := metasOf (asked ewoMktKey ewoPdaKey)
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := fits
  opcode := op
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- The oracle takes its feed's price. -/
def decision : CrankOut := ⟨110_000, 110_000, 220⟩

def callHere : Price :=
  priceCall (chainOf liveOracle (coreMarket 0)) decision ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩

theorem marketLimits : Percolator.Core.Audit.Positions.Limits callHere.mkt.before := by
  change Percolator.Core.Audit.Positions.Limits (Percolator.Rec.Market.readBytes (coreMarket 0).data)
  unfold Percolator.Core.Audit.Positions.Limits Percolator.Core.Audit.Positions.Lending
  decide +kernel

theorem call_allowed : callHere.Allowed := by
  have old : callHere.mkt.old = coreMarket 0 := rfl
  have before : callHere.mkt.before = Percolator.Rec.Market.readBytes (coreMarket 0).data := rfl
  have new : callHere.new = decision.mark := by
    change byteArrayReadU64 ⟨(request decision).toArray⟩ 1 = _
    decide +kernel
  have slot : callHere.c.slot = 220 := rfl
  have oracle : callHere.oracle.key = ewoPdaKey := rfl
  have signed : callHere.oracle.signed := List.mem_singleton_self ewoPdaKey
  have writable : callHere.mkt.writable := by
    change metaIsWritable (metasOf (asked ewoMktKey ewoPdaKey)) ewoMktKey = true
    decide +kernel
  have distinct : callHere.Distinct := by
    change ([ewoMktKey, ewoPdaKey] : List Pubkey).Nodup
    decide
  have size : callHere.ix.size = 9 := by
    change (request decision).toArray.size = 9
    decide +kernel
  have record : Percolator.Core.Audit.MarketAt callHere.mkt.old callHere.pid := by
    rw [old]
    exact ⟨show (1_000_000 : UInt64) ≠ 0 by decide, rfl, by decide +kernel, by decide +kernel⟩
  unfold Price.Allowed
  simp only [Price.diff, Price.budget, Price.gain, Price.step, Price.exact, Price.long, Price.short, Price.kLong,
    Price.kShort, Price.empty, Price.dt, before, new, slot, oracle]
  unfold Percolator.Core.Audit.Fits
  refine ⟨rfl, distinct, size, writable, signed, record, ?_⟩
  decide +kernel

/-! ### The crank of this chain -/

def startHere : Chain := chainOf liveOracle (coreMarket 0)

theorem fits : AgaveTxBounds startHere ewoCrankMetas [] ⟨#[1, FEED_CUSTOM]⟩ :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem unlinked : PinnedUnlinked [pubkeyToBytes ewoPercKey] := by
  unfold PinnedUnlinked
  decide +kernel

/-- The crank of this chain, with Core behaving as `cpi`. -/
abbrev crank (cpi : VerifyCpiHandler) (policy : CpiPolicyNested ewoPid cpi) : Crank :=
  crankOn startHere FEED_CUSTOM cpi [pubkeyToBytes ewoPercKey] policy unlinked fits

theorem decides_here : (crank core core_policy).Decides decision := by
  refine ⟨⟨true, 110_000, 10⟩, ?_, ?_⟩
  · feeds! ⟨true, true, 210, 210, 110_000, 10⟩
  · decide +kernel

theorem ready : Ready startHere := by ready!

section
variable {cpi : VerifyCpiHandler} (policy : CpiPolicyNested ewoPid cpi)

theorem decides : (crank cpi policy).Decides decision := by
  have ho : (crank cpi policy).oracle.before = (crank core core_policy).oracle.before := by
    change Rec.Oracle.readBytes (startHere.acctOrEmpty ewoCfgKey).data =
      Rec.Oracle.readBytes (startHere.acctOrEmpty ewoCfgKey).data
    rfl
  have hm : (crank cpi policy).market.before = (crank core core_policy).market.before := by
    change Percolator.Rec.Market.readBytes (startHere.acctOrEmpty ewoMktKey).data =
      Percolator.Rec.Market.readBytes (startHere.acctOrEmpty ewoMktKey).data
    rfl
  have hfeed : (crank cpi policy).feed.old = (crank core core_policy).feed.old := by
    change startHere.acctOrEmpty ewoLiveKey = startHere.acctOrEmpty ewoLiveKey
    rfl
  have hinp : (crank cpi policy).inputs = (crank core core_policy).inputs := by
    change Query.inputs startHere ewoCrankMetas [] ⟨#[1, FEED_CUSTOM]⟩ ewoPid
        (VerifiedHandler.prefixIndex 5 (Nat.le_refl 5)) =
      Query.inputs startHere ewoCrankMetas [] ⟨#[1, FEED_CUSTOM]⟩ ewoPid
        (VerifiedHandler.prefixIndex 5 (Nat.le_refl 5))
    rfl
  have hkind : (crank cpi policy).kind = (crank core core_policy).kind := rfl
  have hfk : (crank cpi policy).feed.key = (crank core core_policy).feed.key := rfl
  have hR : ∀ q, (crank cpi policy).Reads q ↔ (crank core core_policy).Reads q := fun q => by
    unfold Crank.Reads
    rw [ho, hfeed, hinp, hkind, hfk]
    rfl
  have hF : ∀ q, (crank cpi policy).facts q = (crank core core_policy).facts q := fun q => by
    unfold Crank.facts
    rw [ho, hm]
    rfl
  obtain ⟨q, hr, hf⟩ := decides_here
  exact ⟨q, (hR q).mpr hr, (hF q).symm ▸ hf⟩

theorem allowed : (crank cpi policy).Allowed := crank_allowed (by decide) ready (decides policy)
end

/-- The program decides one thing. -/
theorem decides_one {d : Crank} {o o' : CrankOut} (one : d.Decides o) (two : d.Decides o') : o = o' := by
  obtain ⟨q, reads, is⟩ := one
  obtain ⟨q', reads', is'⟩ := two
  suffices q = q' by
    subst this
    exact Except.ok.inj (is.symm.trans is')
  unfold Crank.Reads at reads reads'
  dsimp only at reads reads'
  obtain ⟨-, s, says, -, price, conf, fresh, -⟩ := reads
  obtain ⟨-, s', says', -, price', conf', fresh', -⟩ := reads'
  obtain rfl : s = s' := Except.ok.inj (says.symm.trans says')
  obtain ⟨f, p, c⟩ := q
  obtain ⟨f', p', c'⟩ := q'
  exact Quote.mk.injEq .. ▸ ⟨Bool.eq_iff_iff.mpr (fresh.trans fresh'.symm), price.trans price'.symm,
    conf.trans conf'.symm⟩

theorem realExample : ∃ d : Crank, d.kind = FEED_CUSTOM ∧ d.Allowed ∧
    CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump ∧
    d.TheRealCoreTakesIt ∧ Deployed d.core.key Percolator.Core.program d.cpi d.linked := by
  obtain ⟨real, isCore, isData, isAccounts, isStart, isEntry, isLeft⟩ :=
    Percolator.Core.Proofs.PriceAnswers.payment callHere (market := ewoMktKey) (oracle := ewoPdaKey)
      (data := request decision) rfl rfl rfl call_allowed marketLimits (by decide +kernel)
  have isCore : real.program = ewoPercKey := isCore
  have isStart : real.start = startHere := isStart
  have policy : CpiPolicyNested ewoPid real.cpi := by
    refine real.policy (isCore ▸ show ewoPercKey ≠ splTokenProgId by decide)
      (isCore ▸ show ewoPercKey ≠ systemProgId by decide) ?_
    rw [isAccounts, isStart]
    decide +kernel
  refine ⟨crank real.cpi policy, rfl, allowed policy, ownAddress ?_, ⟨?_, ?_, fun o is => ?_⟩, ?_⟩
  · decide +kernel
  · change metaIsWritable ewoCrankMetas ewoMktKey = true
    decide +kernel
  · change (startHere.acctOrEmpty ewoMktKey).executable = false
    decide +kernel
  · obtain rfl := decides_one (decides policy) is
    refine ⟨⟨show ewoPercKey ≠ ewoPid by decide, callHere, rfl, rfl, rfl, rfl, rfl, marketLimits, call_allowed⟩,
      fun c₁ wrote _ _ => ?_⟩
    change Accepts real.cpi ewoPercKey (request decision) (asked ewoMktKey ewoPdaKey) c₁
    rw [← isCore, ← isData, ← isAccounts]
    exact real.accepts fun a _ => by
      rw [isStart]
      exact wrote.others a.1 List.not_mem_nil
  · change Deployed ewoPercKey Percolator.Core.program real.cpi [pubkeyToBytes ewoPercKey]
    exact isEntry ▸ isCore ▸ real.deployed

theorem someCallSucceeds : SomeCallSucceeds := by
  refine ⟨fun k listed => ?_, realExample⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact custom
  · exact pyth
  · exact afterHours

theorem promises : Audit.EwmaCrank.Promises :=
  ⟨EwmaCrankPlan.thePrice, EwmaCrankPlan.alwaysWhenItCan, EwmaCrankPlan.neverStuck, EwmaCrankPlan.cranksAddUp,
    EwmaCrankPromises.whoCan, EwmaCrankPromises.succeedsWithTheRealCore, EwmaCrankPromises.asksCoreForThePrice,
    EwmaCrankPromises.nothingElse,
    someCallSucceeds, EwmaCrankPlan.flatFeedStays⟩

#print axioms promises

end Percolator.Oracles.Proofs.EwmaCrankReal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaCrankReal."
