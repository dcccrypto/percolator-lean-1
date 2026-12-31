import Percolator.Oracles.Proofs.PriceFromTheFeedExample

/-!
# A Crank on the chain of the example, with the real Core

On `ready` (see `PriceFromTheFeedExample`) a Crank is allowed, the real Core takes its price, and it succeeds.
`PriceFromTheFeedExamplePrice` shows it as a `Step` of the history.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.PriceFromTheFeed.Example

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.Core
open Percolator.Core.Audit Percolator.Oracles.Audit Percolator.Oracles.Audit.AdapterHistory
open Percolator.Oracles.Audit.PriceFromTheFeed
open Percolator.Oracles.Audit.AdapterCrank (Crank)
open Percolator.Core.Audit.Cranks (Price)
open Percolator.BufferPools.Audit.ShareValue (Step)
open Percolator.Core.Proofs.Story (World chain dex market mint payer vault nothingYet blank withDex keys)
open Percolator.Oracles.Proofs.AdapterRuns (pid adapter authority bump feed source)
open Percolator.Oracles.Proofs.AdapterCrankReal (update)


/-! ### A Crank on that chain, with the real Core -/

def priceCall : Price where
  c := ready
  pid := coreId
  sg := [authority]
  ix := ⟨(Percolator.Oracles.Audit.AdapterCrank.request update).toArray⟩
  metas := metasOf (Percolator.Core.Audit.PriceAnswers.asked market authority)
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem marketLimits : Percolator.Core.Audit.Positions.Limits priceCall.mkt.before := by
  rw [show priceCall.mkt.before = Percolator.Rec.Market.readBytes body.data from marketBytes]
  unfold Percolator.Core.Audit.Positions.Limits Percolator.Core.Audit.Positions.Lending
  decide +kernel

theorem priceAllowed : priceCall.Allowed := by
  have new : priceCall.new = 100_000_000 := by
    change byteArrayReadU64 ⟨(Percolator.Oracles.Audit.AdapterCrank.request update).toArray⟩ 1 = _
    decide +kernel
  have slot : priceCall.c.slot = 1001 := by
    change ready.slot = 1001
    decide +kernel
  have oracle : priceCall.oracle.key = authority := rfl
  have signed : priceCall.oracle.signed := List.mem_singleton_self authority
  have writable : priceCall.mkt.writable := by
    change metaIsWritable (metasOf (Percolator.Core.Audit.PriceAnswers.asked market authority)) market = true
    decide +kernel
  have distinct : priceCall.Distinct := by
    change ([market, authority] : List Pubkey).Nodup
    decide
  have size : priceCall.ix.size = 9 := by
    change (Percolator.Oracles.Audit.AdapterCrank.request update).toArray.size = 9
    decide +kernel
  have old : priceCall.mkt.old = body.at_ market := marketReady
  have record : Percolator.Core.Audit.MarketAt priceCall.mkt.old priceCall.pid := by
    rw [old]
    refine ⟨show (10000000 : UInt64) ≠ 0 by decide, rfl, ?_, ?_⟩
    all_goals decide +kernel
  have before : priceCall.mkt.before = Percolator.Rec.Market.readBytes body.data := marketBytes
  unfold Price.Allowed
  simp only [Price.diff, Price.budget, Price.gain, Price.step, Price.exact, Price.long, Price.short,
    Price.kLong, Price.kShort, Price.empty, Price.dt, before, new, slot, oracle]
  unfold Percolator.Core.Audit.Fits
  refine ⟨rfl, distinct, size, writable, signed, record, ?_⟩
  decide +kernel

def crankMetas : List TxAccMeta := [⟨adapter, true⟩, ⟨market, true⟩, ⟨authority, false⟩, ⟨coreId, false⟩]

theorem unlinked : PinnedUnlinked [pubkeyToBytes coreId] := by
  unfold PinnedUnlinked
  decide +kernel

/-- A Crank on any chain. The chain is a variable here, so that nothing unfolds `ready` while the record is built. -/
def crankOn (c : Chain) (fits : AgaveTxBounds c crankMetas [] ⟨⟨[1]⟩⟩) (cpi : VerifyCpiHandler)
    (policy : CpiPolicyNested pid cpi) : Crank where
  c := c
  pid := pid
  sg := []
  ix := ⟨⟨[1]⟩⟩
  metas := crankMetas
  cpi := cpi
  linked := [pubkeyToBytes coreId]
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := fits
  opcode := ⟨by decide, rfl⟩
  policy := policy
  unlinked := unlinked

theorem crankFits : AgaveTxBounds ready crankMetas [] ⟨⟨[1]⟩⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

def crankOf (cpi : VerifyCpiHandler) (policy : CpiPolicyNested pid cpi) : Crank := crankOn ready crankFits cpi policy

section
variable {cpi : VerifyCpiHandler} (policy : CpiPolicyNested pid cpi)

theorem decided : (crankOf cpi policy).facts.decides = .ok update := by
  have same (c : Chain) (fits : AgaveTxBounds c crankMetas [] ⟨⟨[1]⟩⟩) : (crankOn c fits cpi policy).facts =
      (crankOn c fits defaultCpiHandler (defaultCpiHandler_satisfies_cpiPolicyNested pid)).facts := rfl
  unfold crankOf
  rw [same]
  decide +kernel

theorem allowed : (crankOf cpi policy).Allowed := by
  have writable : (crankOf cpi policy).market.writable := by
    change metaIsWritable crankMetas market = true
    decide +kernel
  obtain ⟨isAdapter, prog, mkt, dex_, number, -⟩ := adapterReady
  refine ⟨?_, isAdapter, ?_, writable, ?_, update, decided policy⟩
  · change ([adapter, market, authority, coreId] : List Pubkey).Nodup
    decide
  · change IsRecord (ready.acctOrEmpty market) coreId Percolator.Rec.Market.size Percolator.Rec.Market.marker
    rw [marketReady]
    refine ⟨show (10000000 : UInt64) ≠ 0 by decide, rfl, ?_, ?_⟩
    all_goals decide +kernel
  · change ((adapterAt ready adapter).percProg, (adapterAt ready adapter).market, (adapterAt ready adapter).dex,
        (adapterAt ready adapter).marketId) =
      (coreId, market, (marketAt ready market).dex, (marketAt ready market).marketId)
    rw [prog, mkt, dex_, number, marketDex, marketNumber]

theorem address : (crankOf cpi policy).SignsAsItself := by
  change IsProgramAddress (AdapterInit.seeds adapter) (adapterAt ready adapter).pdaBump pid authority
  rw [adapterBump]
  unfold IsProgramAddress
  decide +kernel

theorem marketPlain : (crankOf cpi policy).market.old.executable = false := by
  change (ready.acctOrEmpty market).executable = false
  rw [marketReady]
  rfl
end

/-- A Crank on the reached chain succeeds, with the real Core deployed behind it. -/
theorem crank : ∃ d : Crank, d.c = ready ∧ d.pid = ada.progId ∧ d.adapter.key = adapter ∧ d.market.key = market ∧
    d.facts.decides = .ok update ∧ d.ok ∧ Deployed coreId Percolator.Core.program d.cpi d.linked ∧
    d.core.key = coreId ∧ d.metas = crankMetas ∧ d.sg = [] ∧
    -- if the call is made, what comes back in the market is what the price instruction leaves
    (∀ c₂ mem inv mem', Presents mem inv coreId (Percolator.Oracles.Audit.AdapterCrank.request update) d.asked d.c →
      d.cpi mem inv = (0, mem') → WrittenBack mem' inv d.asked c₂ →
      CpiAccountSnapshot.of (c₂.acctOrEmpty market) =
        CpiAccountSnapshot.of (priceCall.committed.acctOrEmpty market)) := by
  obtain ⟨real, isCore, isData, isAccounts, isStart, isEntry, isLeft⟩ :=
    Percolator.Core.Proofs.PriceAnswers.payment priceCall rfl rfl rfl priceAllowed marketLimits
      (by decide +kernel)
  replace isCore : real.program = coreId := isCore
  have policy : CpiPolicyNested pid real.cpi := by
    refine real.policy (isCore ▸ show coreId ≠ splTokenProgId by decide)
      (isCore ▸ show coreId ≠ systemProgId by decide) ?_
    rw [isAccounts, isStart]
    change ∀ a ∈ Percolator.Core.Audit.PriceAnswers.asked market authority,
      a.2.1 = true → (ready.acctOrEmpty a.1).owner ≠ pid
    decide +kernel
  have deployed : Deployed coreId Percolator.Core.program real.cpi [pubkeyToBytes coreId] :=
    isEntry ▸ isCore ▸ real.deployed
  have back : ∀ c₂ mem inv mem',
      Presents mem inv coreId (Percolator.Oracles.Audit.AdapterCrank.request update)
        (Percolator.Core.Audit.PriceAnswers.asked market authority) ready →
      real.cpi mem inv = (0, mem') →
      WrittenBack mem' inv (Percolator.Core.Audit.PriceAnswers.asked market authority) c₂ →
      CpiAccountSnapshot.of (c₂.acctOrEmpty market) =
        CpiAccountSnapshot.of (priceCall.committed.acctOrEmpty market) := by
    intro c₂ mem inv mem' shown run written
    rw [← isCore, ← isData, ← isAccounts] at shown
    rw [← isAccounts] at written
    rw [← isLeft]
    exact real.left_written (c₁ := ready) (by
      rw [isStart]
      exact fun _ _ => rfl) (isStart ▸ rfl) shown run written (a := (market, true, false))
      (by rw [isAccounts]; exact List.mem_cons_self) rfl
  refine ⟨crankOf real.cpi policy, rfl, rfl, rfl, rfl, decided policy, ?_, deployed, rfl, rfl, rfl, back⟩
  refine AdapterCrankReal.succeedsWithTheRealCore _ (allowed policy) (address policy)
    ⟨marketPlain policy, fun u is => ?_⟩
  obtain rfl : update = u := Except.ok.inj ((decided policy).symm.trans is)
  refine ⟨⟨show coreId ≠ pid by decide, priceCall, rfl, rfl, rfl, rfl, rfl, marketLimits, priceAllowed⟩, fun c₁ wrote _ _ => ?_⟩
  change Accepts real.cpi coreId (Percolator.Oracles.Audit.AdapterCrank.request update)
    (Percolator.Core.Audit.PriceAnswers.asked market authority) c₁
  rw [← isCore, ← isData, ← isAccounts]
  exact real.accepts (fun a _ => by
    rw [isStart]
    exact wrote.others a.1 List.not_mem_nil) (isStart ▸ wrote.sysvars)

#print axioms crank
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.PriceFromTheFeed.Example."

end Percolator.Oracles.Proofs.PriceFromTheFeed.Example
