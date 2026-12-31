import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Proofs.PriceAnswers
import Percolator.Oracles.Proofs.AdapterRuns
import Percolator.Oracles.Proofs.AdapterCrankPromises

/-!
# Percolator.Oracles.Proofs.AdapterCrankReal

A crank with the real Core: that Core accepts the price is Core's own promise (`Core.Proofs.PriceAnswers`), used on the
chain that the adapter is cranked on.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrankReal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Core.Proofs (RealCall)
open Percolator.Core.Audit.Cranks (Price)
open Percolator.Core.Proofs.PriceAnswers (core_runs)
open Percolator.Core.Audit.PriceAnswers
open Percolator.Oracles.Audit.AdapterCrank
open Percolator.Oracles.Proofs.AdapterRuns

def update : UInt64 := 100_000_000

def data : ByteArray := setup FEED_CUSTOM 0 (recorded 1 100 100 100)

/-- A market of Core with no price yet and nobody in it. Its price key is the adapter's address. -/
def coreMarket : ChainAcct :=
  ⟨market, core, 1_000_000, bytes Percolator.Rec.Market.size.toNat [(0, u32ToLeBytes MAGIC_MARKET), (8, u64 7),
    (16, key AdapterRuns.dex), (48, key authority),
    (Percolator.Rec.Market.maxStalenessOff.toNat, u64 1000), (Percolator.Rec.Market.maxMoveBpsOff.toNat, u64 100),
    (Percolator.Rec.Market.imBpsOff.toNat, u64 700), (Percolator.Rec.Market.mmBpsOff.toNat, u64 600),
    (Percolator.Rec.Market.minMmOff.toNat, u64 1),
    (Percolator.Rec.Market.kLongOff.toNat, u64 K_ZERO), (Percolator.Rec.Market.kShortOff.toNat, u64 K_ZERO),
    (Percolator.Rec.Market.crossMarginBufferAuthOff.toNat, key authority),
    (Percolator.Rec.Market.premiumEwmaOff.toNat, u64 PREM_ZERO),
    (Percolator.Rec.Market.fundingOwedOff.toNat, u64 PREM_ZERO)], false⟩

def start : Chain :=
  { chain [adapterAccount data, coreMarket, ⟨core, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩,
      ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩] with slot := 100 }

/-! ### The price, set by Core -/

def priceCall : Price where
  c := start
  pid := core
  sg := [authority]
  ix := ⟨(request update).toArray⟩
  metas := metasOf (asked market authority)
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem marketLimits : Percolator.Core.Audit.Positions.Limits priceCall.mkt.before := by
  change Percolator.Core.Audit.Positions.Limits (Percolator.Rec.Market.readBytes coreMarket.data)
  unfold Percolator.Core.Audit.Positions.Limits Percolator.Core.Audit.Positions.Lending
  decide +kernel

theorem priceAllowed : priceCall.Allowed := by
  have old : priceCall.mkt.old = coreMarket := rfl
  have before : priceCall.mkt.before = Percolator.Rec.Market.readBytes coreMarket.data := rfl
  have new : priceCall.new = 100_000_000 := by
    change byteArrayReadU64 ⟨(request update).toArray⟩ 1 = _
    decide +kernel
  have slot : priceCall.c.slot = 100 := rfl
  have oracle : priceCall.oracle.key = authority := rfl
  have signed : priceCall.oracle.signed := List.mem_singleton_self authority
  have writable : priceCall.mkt.writable := by
    change metaIsWritable (metasOf (asked market authority)) market = true
    decide +kernel
  have distinct : priceCall.Distinct := by
    change ([market, authority] : List Pubkey).Nodup
    decide
  have size : priceCall.ix.size = 9 := by
    change (request update).toArray.size = 9
    decide +kernel
  have record : Percolator.Core.Audit.MarketAt priceCall.mkt.old priceCall.pid := by
    rw [old]
    exact ⟨show (1_000_000 : UInt64) ≠ 0 by decide, rfl, by decide +kernel, by decide +kernel⟩
  unfold Price.Allowed
  simp only [Price.diff, Price.budget, Price.gain, Price.step, Price.exact, Price.long, Price.short, Price.kLong,
    Price.kShort, Price.empty, Price.dt, before, new, slot, oracle]
  unfold Percolator.Core.Audit.Fits
  refine ⟨rfl, distinct, size, writable, signed, record, ?_⟩
  decide +kernel

theorem payment : ∃ r : RealCall, r.program = core ∧ r.data = request update ∧
    r.accounts = asked market authority ∧ r.start = start ∧
    r.entry = Percolator.Core.program := by
  obtain ⟨r, a, b, c, d, e, -⟩ :=
    Percolator.Core.Proofs.PriceAnswers.payment priceCall rfl rfl rfl priceAllowed marketLimits
      (by decide +kernel)
  exact ⟨r, a, b, c, d, e⟩

/-! ### In general: the crank succeeds with the real Core -/

theorem succeedsWithTheRealCore : SucceedsWithTheRealCore := fun d may address real =>
  AdapterCrankPromises.works d may address ⟨real.1, fun u decided => by
    obtain ⟨takes, answers⟩ := real.2 u decided
    have none_ : Wrote d.c d.c d.pid [] := ⟨nofun, nofun, fun _ _ get _ => get, fun _ _ => rfl, rfl, rfl⟩
    exact answers d.c none_ takes.1 (core_runs takes none_ ⟨List.not_mem_nil, List.not_mem_nil⟩)⟩

/-! ### A chain on which all of this holds -/

theorem fits : AgaveTxBounds start crankMetas [] crankIx := ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem unlinked : PinnedUnlinked [pubkeyToBytes core] := by
  unfold PinnedUnlinked
  decide +kernel

/-- A crank on the chain `c`, with Core behaving as `cpi`. -/
def crankAt (c : Chain) (fits : AgaveTxBounds c crankMetas [] crankIx) (cpi : VerifyCpiHandler)
    (policy : CpiPolicyNested pid cpi) : Crank where
  c := c
  pid := pid
  sg := []
  ix := crankIx
  metas := crankMetas
  cpi := cpi
  linked := [pubkeyToBytes core]
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := fits
  opcode := ⟨by decide, rfl⟩
  policy := policy
  unlinked := unlinked

/-- The crank of this chain, with Core behaving as `cpi`. -/
abbrev crank (cpi : VerifyCpiHandler) (policy : CpiPolicyNested pid cpi) : Crank := crankAt start fits cpi policy

/-- What a crank decides does not depend on what Core answers. Said of any chain, so that the kernel does not run the
checks of this one again. -/
theorem decided_any {c : Chain} {fits : AgaveTxBounds c crankMetas [] crankIx} {cpi cpi' : VerifyCpiHandler}
    {policy : CpiPolicyNested pid cpi} (policy' : CpiPolicyNested pid cpi') {u : Except UInt64 UInt64}
    (is : (crankAt c fits cpi policy).facts.decides = u) : (crankAt c fits cpi' policy').facts.decides = u := is

deriving instance DecidableEq for Except

theorem decided_here : (crank accepting accepting_allowed).facts.decides = .ok update := by decide +kernel

theorem adapter_here : IsRecord (adapterAccount data) pid Rec.Adapter.size Rec.Adapter.marker :=
  ⟨show (1_000_000 : UInt64) ≠ 0 by decide, rfl, by decide +kernel, by decide +kernel⟩

theorem market_here : IsRecord coreMarket core Percolator.Rec.Market.size Percolator.Rec.Market.marker :=
  ⟨show (1_000_000 : UInt64) ≠ 0 by decide, rfl, by decide +kernel, by decide +kernel⟩

section
variable {cpi : VerifyCpiHandler} (policy : CpiPolicyNested pid cpi)

theorem decided : (crank cpi policy).facts.decides = .ok update :=
  decided_any policy decided_here

theorem allowed : (crank cpi policy).Allowed := by
  have market : (crank cpi policy).market.writable := by
    change metaIsWritable crankMetas market = true
    decide +kernel
  refine ⟨?_, adapter_here, market_here, market, ?_, update, decided policy⟩
  · change ([adapter, AdapterRuns.market, authority, core] : List Pubkey).Nodup
    decide
  · change ((Rec.Adapter.readBytes data).percProg, (Rec.Adapter.readBytes data).market,
        (Rec.Adapter.readBytes data).dex, (Rec.Adapter.readBytes data).marketId) =
      (core, AdapterRuns.market, (Percolator.Rec.Market.readBytes coreMarket.data).dex,
        (Percolator.Rec.Market.readBytes coreMarket.data).marketId)
    decide +kernel

theorem ownAddress : CanonicalBump (Audit.AdapterInit.seeds (crank cpi policy).adapter.key) (crank cpi policy).pid
    (crank cpi policy).authority.key (crank cpi policy).adapter.before.pdaBump := by
  change CanonicalBump (Audit.AdapterInit.seeds adapter) pid authority (Rec.Adapter.readBytes data).pdaBump
  rw [show (Rec.Adapter.readBytes data).pdaBump = bump by decide +kernel]
  exact authority_signs
end

theorem realExample : ∃ d : Crank, d.Allowed ∧
    CanonicalBump (Audit.AdapterInit.seeds d.adapter.key) d.pid d.authority.key d.adapter.before.pdaBump ∧
    d.TheRealCoreTakesIt ∧ Deployed d.core.key Percolator.Core.program d.cpi d.linked := by
  obtain ⟨real, isCore, isData, isAccounts, isStart, isEntry⟩ := payment
  have policy : CpiPolicyNested pid real.cpi := by
    refine real.policy (isCore ▸ show core ≠ splTokenProgId by decide) (isCore ▸ show core ≠ systemProgId by decide) ?_
    rw [isAccounts, isStart]
    change ∀ a ∈ asked market authority, a.2.1 = true → (start.acctOrEmpty a.1).owner ≠ pid
    decide +kernel
  refine ⟨crank real.cpi policy, allowed policy, ownAddress policy, ⟨rfl, fun u is => ?_⟩, ?_⟩
  · obtain rfl : update = u := Except.ok.inj ((decided policy).symm.trans is)
    refine ⟨⟨show core ≠ pid by decide, priceCall, rfl, rfl, rfl, rfl, rfl, marketLimits, priceAllowed⟩,
      fun c₁ wrote _ _ => ?_⟩
    change Accepts real.cpi core (request update) (asked market authority) c₁
    rw [← isCore, ← isData, ← isAccounts]
    exact real.accepts (fun a _ => by
      rw [isStart]
      exact wrote.others a.1 List.not_mem_nil) (isStart ▸ wrote.sysvars)
  · change Deployed core Percolator.Core.program real.cpi [pubkeyToBytes core]
    exact isEntry ▸ isCore ▸ real.deployed

theorem promises : Audit.AdapterCrank.Promises :=
  ⟨AdapterCrank.thePrice, AdapterCrank.alwaysWhenThereIsOne, AdapterCrankPromises.whoCan, succeedsWithTheRealCore,
    AdapterCrankPromises.asksCoreForThePrice, AdapterCrankPromises.nothingElse, crankExample, realExample⟩

#print axioms promises

end Percolator.Oracles.Proofs.AdapterCrankReal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterCrankReal."
