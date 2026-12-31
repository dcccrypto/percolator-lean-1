import Percolator.Oracles.Proofs.PriceFromTheFeedExampleRecord

/-!
# The premises of issue #447 hold together

One history of the two real programs. Core makes a DEX (InitDex) and a market whose price key is the address that the
adapter signs with (CreateMarket). Then the adapter is set up for this market (Init) and, a slot later, reads its feed
(Record). The chain `ready` that this leaves can be reached by both deployed programs, and in it all of `Fed` holds,
except `own`, which is assumed (it says that there is no SHA-256 collision). `premises` gives a step from there.
A Crank on `ready` is in `PriceFromTheFeedExampleCrank`.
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


theorem adapter_on : ¬ ConcreteIsOffCurvePda adapter := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

theorem signers_on : ∀ k ∈ initCall.sg, ¬ ConcreteIsOffCurvePda k := by
  intro k member
  obtain rfl := List.mem_singleton.mp member
  exact adapter_on

theorem free_given : beside.accts fresh.key = none := by rfl

theorem passed : set.slot.toNat ≤ later.slot.toNat := by decide +kernel

theorem adaInit : EntryStep ada given_ (.ours initCall.metas initCall.sg initCall.ix initCall.calls) set :=
  initIs ▸ ours initCall initOk signers_on

theorem adaRecord : EntryStep ada later (.ours recordCall.metas recordCall.sg recordCall.ix recordCall.calls) ready :=
  recordIs ▸ ours recordCall recordOk nofun

theorem adaReached : Reached Percolator.Oracle.Adapter.dispatch ada ready := by
  refine ⟨rfl, show pid ≠ systemProgId by decide, beside, _, ⟨fun k => ?_, fun k a found => ?_⟩,
    .entry (added (p := systemProgId) free_given (show systemProgId ≠ pid by decide) (by decide)
      (.inr (by decide +kernel)))
    (.entry adaInit (.time (c' := later) passed rfl (.entry adaRecord (.nil _))))⟩
  rotate_left
  · dsimp only [beside, put] at found
    split at found
    · obtain rfl := Option.some.inj found
      decide
    split at found
    · obtain rfl := Option.some.inj found
      decide
    by_cases in_ : k ∈ keys
    · obtain ⟨x, member, rfl⟩ := Percolator.Core.Proofs.Story.exists_of (w := created) in_
      have alive : ∀ y ∈ Percolator.Core.Proofs.Story.allAccounts created, y.lamports ≠ 0 := by decide +kernel
      rw [← Option.some.inj ((Percolator.Core.Proofs.Story.accts_of member).symm.trans found)]
      exact alive x member
    · exact nomatch (Percolator.Core.Proofs.Story.nothing in_).symm.trans found
  show (beside.acctOrEmpty k).owner ≠ pid
  unfold beside
  rw [holds_put, holds_put]
  split
  · exact show source ≠ pid by decide
  split
  · exact show systemProgId ≠ pid by decide
  by_cases in_ : k ∈ keys
  · obtain ⟨x, member, rfl⟩ := Percolator.Core.Proofs.Story.exists_of (w := created) in_
    rw [Percolator.Core.Proofs.Story.holds member]
    revert x
    decide +kernel
  · rw [Percolator.Core.Proofs.Story.empty in_]
    exact show Pubkey.zero ≠ pid by decide

theorem init_as_core : EntryStep core given_ (.other pid) set :=
  initIs ▸ others initCall initOk (k := adapter) (p := pid) (by decide) (by decide +kernel)
    (by rw [initIs]; decide +kernel) (show pid ≠ coreId by decide) (by decide)

theorem record_as_core : EntryStep core later (.other pid) ready :=
  recordIs ▸ others recordCall recordOk (k := adapter) (p := pid) (by decide) (by decide +kernel)
    (by rw [recordIs]; decide +kernel) (show pid ≠ coreId by decide) (by decide)

theorem coreReached : Reached Percolator.Core.program core ready := by
  obtain ⟨_, initDex⟩ := Percolator.Core.Proofs.Story.to_withDex
  obtain ⟨_, createMarket⟩ := marketMade
  have program_free : (chain created).accts coreProgram.key = none :=
    Percolator.Core.Proofs.Story.nothing (by decide +kernel)
  have feed_free : (put (chain created) coreProgram).accts feedAccount.key = none := by
    dsimp only [put]
    rw [ite_eq_right (show feedAccount.key ≠ coreProgram.key by decide)]
    exact Percolator.Core.Proofs.Story.nothing (by decide +kernel)
  exact ⟨rfl, show coreId ≠ systemProgId by decide, chain nothingYet, _, Percolator.Core.Proofs.Story.starts_new,
    .entry Percolator.Core.Proofs.Story.given (.entry initDex (.entry createMarket
    (.entry (added (p := systemProgId) program_free (show systemProgId ≠ coreId by decide) (by decide) (.inl rfl))
    (.entry (added (p := source) feed_free (show source ≠ coreId by decide) (by decide) (.inl rfl))
    (.entry (added (p := systemProgId) free_given (show systemProgId ≠ coreId by decide) (by decide)
      (.inr (by decide +kernel)))
    (.entry init_as_core (.time (c' := later) passed rfl (.entry record_as_core (.nil _)))))))))⟩

/-! ### What is in `ready` -/

theorem marketReady : ready.acctOrEmpty market = body.at_ market := by
  unfold ready later set given_ beside
  dsimp only
  rw [holds_put, ite_eq_right (show market ≠ afterRecord.key by decide)]
  change (put (put (put (put (chain created) coreProgram) feedAccount) fresh) afterInit).acctOrEmpty market = _
  rw [holds_put, ite_eq_right (show market ≠ afterInit.key by decide), holds_put,
    ite_eq_right (show market ≠ fresh.key by decide), holds_put, ite_eq_right (show market ≠ feedAccount.key by decide),
    holds_put, ite_eq_right (show market ≠ coreProgram.key by decide)]
  exact Percolator.Core.Proofs.Story.holds (w := created) (a := body.at_ market) (by
    unfold created
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem adapterHeld : ready.acctOrEmpty adapter = afterRecord := by
  unfold ready
  rw [holds_put]
  exact ite_eq_left rfl

/-- What the adapter account holds after Init and Record. -/
theorem adapterReady : IsRecord (ready.acctOrEmpty adapter) pid Rec.Adapter.size Rec.Adapter.marker ∧
    (adapterAt ready adapter).percProg = coreId ∧ (adapterAt ready adapter).market = market ∧
    (adapterAt ready adapter).dex = dex ∧ (adapterAt ready adapter).marketId = 1 ∧
    (adapterAt ready adapter).pdaBump = bump := by
  unfold IsRecord adapterAt
  rw [adapterHeld]
  decide +kernel

theorem marketBytes : marketAt ready market = Percolator.Rec.Market.readBytes body.data := by
  unfold marketAt
  rw [marketReady]
  rfl

theorem marketHere : MarketOf ready core.progId dex market := by
  unfold MarketOf
  rw [marketBytes, marketReady]
  refine ⟨rfl, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem marketKey : (marketAt ready market).oracleAuth = authority := by
  rw [marketBytes]
  decide +kernel

theorem marketNumber : (marketAt ready market).marketId = 1 := by
  rw [marketBytes]
  decide +kernel

theorem marketDex : (marketAt ready market).dex = dex := marketHere.2.2.2

theorem adapterBump : (adapterAt ready adapter).pdaBump = bump := adapterReady.2.2.2.2.2


/-! ### The premises of the goals -/

/-- All of `Fed`. Its last field is assumed: no other adapter has the same address. -/
theorem fed (own : ∀ b bump, IsProgramAddress (AdapterInit.seeds b) bump ada.progId authority → b = adapter) :
    Fed ada core ready dex market adapter := by
  obtain ⟨isAdapter, prog, mkt, dex_, number, -⟩ := adapterReady
  refine ⟨⟨adaReached, coreReached, show pid ≠ coreId by decide⟩, marketHere, isAdapter, ?_, ?_, ?_, ?_⟩
  · exact ⟨prog, mkt, dex_, number.trans marketNumber.symm⟩
  · rw [marketKey, adapterBump]
    unfold IsProgramAddress
    decide +kernel
  · rw [marketKey]
    refine ⟨?_, rfl, fun no => no rfl, by decide, by decide⟩
    show ConcreteIsOffCurvePda authority
    unfold ConcreteIsOffCurvePda
    decide +kernel
  · rw [marketKey]
    exact own

def third : Pubkey := ⟨5, 6, 7, 8⟩

theorem idle {dep : Deployment} (c : Chain) (notOurs : third ≠ dep.progId) : EntryStep dep c (.other third) c :=
  .other notOurs ⟨Nat.le_refl _, fun _ a was _ => ⟨a.lamports, Nat.le_refl _, was⟩,
    fun target k a _ before is owns => by
      rcases before with none_ | ⟨b, some_, not_⟩
      · rw [none_] at is
        cases is
      · rw [some_] at is
        exact absurd owns (Option.some.inj is ▸ not_),
    fun no => absurd no (show third ≠ splTokenProgId by decide)⟩ rfl

/-- **The premises of `ThePriceIsTheFeeds` and `ItStaysFed` hold together.** -/
theorem premises (own : ∀ b bump, IsProgramAddress (AdapterInit.seeds b) bump ada.progId authority → b = adapter) :
    Fed ada core ready dex market adapter ∧ Step ada core ready (.other third) [] ready ∧
    MarketOf ready core.progId dex market ∧ (marketAt ready market).marketId = (marketAt ready market).marketId :=
  ⟨fed own, .third (idle ready (show third ≠ pid by decide)) (idle ready (show third ≠ coreId by decide)),
    marketHere, rfl⟩

#print axioms premises
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.PriceFromTheFeed.Example."

end Percolator.Oracles.Proofs.PriceFromTheFeed.Example
