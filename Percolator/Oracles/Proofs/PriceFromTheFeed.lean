import Percolator.Oracles.Audit.PriceFromTheFeed
import Percolator.Oracles.Proofs.AdapterCrankPromises
import Percolator.Oracles.Proofs.AdapterHistory
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.HistoryOps
import Percolator.BufferPools.Proofs.ShareCore
import Percolator.BufferPools.Proofs.WithdrawArrives

/-! # A market with the oracle adapter gets its price from the feed only

Proofs of `Oracles/Audit/PriceFromTheFeed.lean` (issue #447), in five steps. -/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.PriceFromTheFeed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator Percolator.Oracles.Audit
open Percolator.Core.Audit Percolator.Oracles.Audit.AdapterHistory Percolator.Oracles.Audit.AdapterCrank
open Percolator.Oracles.Audit.PriceFromTheFeed
open Percolator.BufferPools.Audit.ShareValue (Step CoreRun CoreRuns)
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler
open Percolator.Oracle Percolator.OracleAdapter

def SamePrice (m m' : Percolator.Rec.Market) : Prop :=
  m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort

private theorem entry_slot {dep : Deployment} {a b : Chain} {e : TxEntry} (run : EntryStep dep a e b) :
    b.slot = a.slot := by
  cases run with
  | ours => rfl
  | other _ _ sameClock => rw [sameClock]

/-- One instruction of Core moves the price only to the clock's slot, and only with the price key. -/
private theorem one_price {core : Deployment} {a b : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} {dex mkt : Pubkey} (reached : Reached Percolator.Core.program core a)
    (run : EntryStep core a (.ours metas sg data calls) b) (was : MarketOf a core.progId dex mkt)
    (is : MarketOf b core.progId dex mkt) :
    SamePrice (marketAt a mkt) (marketAt b mkt) ∨
      (marketAt b mkt).lastOracleSlot = a.slot ∧ (marketAt a mkt).oracleAuth ∈ sg := by
  have dexIs := Core.Proofs.Never.everyRecordNamesARealDex core dex mkt a reached (.inl was)
  rcases Core.Proofs.Lend.pricesMoveOnlyInAPriceUpdate core dex mkt a b _ ⟨reached, dexIs, run⟩ was is with
    same | ⟨metas', sg', data', calls', eq, byte, signed, -⟩
  · exact .inl same
  cases eq
  have sane := (Core.Proofs.Never.reached_sane Core.Proofs.Never.opsStep reached)
  have saneAfter := (Core.Proofs.Never.opsStep core a b metas sg data calls reached sane.1 sane.2 run).2 dex
  have holds : (b.acctOrEmpty mkt).lamports ≠ 0 := saneAfter.2.2.2 mkt (.inr (.inl is))
  refine Core.Proofs.Pays.of_call Percolator.Core.itself
    (Q := fun x => x = b → SamePrice (marketAt a mkt) (marketAt x mkt) ∨
      (marketAt x mkt).lastOracleSlot = a.slot ∧ (marketAt a mkt).oracleAuth ∈ sg)
    reached.1 byte run (fun d ok _ start _ _ done => ?_) rfl
  obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Core.Audit.Cranks.routes_price ok
  have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
  let call : Core.Audit.Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
  have fine : call.ok := ok
  obtain ⟨_, -, now, -, -, only⟩ := Core.Audit.Cranks.price_written call fine
  have after : marketAt d.committed mkt = marketAt d.after mkt := by
    unfold marketAt
    rw [d.after_acct ok (.inl (by rw [done]; exact holds))]
  unfold SamePrice
  rw [after]
  by_cases here : mkt = call.mkt.key
  · refine .inr ⟨?_, signed⟩
    rw [show marketAt d.after mkt = call.mkt.after from by rw [here]; rfl, now, ← start]
    rfl
  · have untouched : d.after.acctOrEmpty mkt = d.c.acctOrEmpty mkt :=
      call.after_of_onlyChanges fine only fun m => here (List.mem_singleton.mp m)
    have eq : marketAt d.after mkt = marketAt a mkt := by
      unfold marketAt
      rw [untouched, start]
    rw [eq]
    exact .inl ⟨rfl, rfl, rfl, rfl⟩

/-- An instruction of another program leaves a market of Core as it is. -/
private theorem other_market {core : Deployment} {a b : Chain} {p dex mkt : Pubkey}
    (reached : Reached Percolator.Core.program core a) (run : EntryStep core a (.other p) b)
    (was : MarketOf a core.progId dex mkt) :
    MarketOf b core.progId dex mkt ∧ marketAt b mkt = marketAt a mkt := by
  obtain ⟨owner, data, -⟩ := Core.Proofs.Never.other_data reached.2.1 run mkt was.1
  have same : marketAt b mkt = marketAt a mkt := congrArg Rec.Market.readBytes data
  refine ⟨?_, same⟩
  unfold MarketOf
  rw [same, owner, data]
  exact ⟨was.1, was.2.1, was.2.2.1, was.2.2.2⟩

private theorem history {core : Deployment} {c c' : Chain} {runs : List CoreRun} (path : CoreRuns core c runs c') :
    ∃ es, HistoryPath (EntryStep core) c es c' := by
  induction path with
  | nil => exact ⟨[], .nil _⟩
  | core run _ ih => exact ih.elim fun es rest => ⟨_, .entry run rest⟩
  | other run _ ih => exact ih.elim fun es rest => ⟨_, .entry run rest⟩

/-- A market that is gone does not come back with its old number. -/
private theorem gone_stays {core : Deployment} {c c' : Chain} {runs : List CoreRun} {dex mkt : Pubkey}
    {n : UInt64} (reached : Reached Percolator.Core.program core c) (path : CoreRuns core c runs c')
    (live : Core.Proofs.Never.LiveDex c core.progId dex) (below : n < (dexAt c dex).nextMarketId)
    (gone : ¬ MarketOf c core.progId dex mkt) (is : MarketOf c' core.progId dex mkt) :
    (marketAt c' mkt).marketId ≠ n := by
  obtain ⟨es, path⟩ := history path
  have end_ := Core.Proofs.Never.along Core.Proofs.Never.opsStep
    (Inv := fun x => Core.Proofs.Never.LiveDex x core.progId dex ∧ n < (dexAt x dex).nextMarketId ∧
      (MarketOf x core.progId dex mkt → n < (marketAt x mkt).marketId))
    path reached (Core.Proofs.Never.reached_numbered Core.Proofs.Never.opsStep reached)
    ⟨live, below, fun is => absurd is gone⟩ (by
      intro a b _ _ step _ ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets dex mkt is with ⟨was, rules⟩ | ⟨_, fresh, _⟩
      · rw [Core.Proofs.Never.counters_number rules]
        exact market was
      · exact UInt64.lt_of_lt_of_le below fresh)
  intro same
  have later := end_.2.2.2 is
  rw [same] at later
  exact UInt64.lt_irrefl _ later

/-! ### Step 1: what Core's instructions can do to the price -/
theorem core_runs_price {core : Deployment} {c c' : Chain} {runs : List CoreRun} {dex mkt : Pubkey}
    (reached : Reached Percolator.Core.program core c) (path : CoreRuns core c runs c')
    (was : MarketOf c core.progId dex mkt) (is : MarketOf c' core.progId dex mkt)
    (same : (marketAt c' mkt).marketId = (marketAt c mkt).marketId) :
    Reached Percolator.Core.program core c' ∧ (marketAt c' mkt).oracleAuth = (marketAt c mkt).oracleAuth ∧
    (SamePrice (marketAt c mkt) (marketAt c' mkt) ∨
      (marketAt c' mkt).lastOracleSlot = c.slot ∧ ∃ r ∈ runs, (marketAt c mkt).oracleAuth ∈ r.signers) := by
  induction path with
  | nil => exact ⟨reached, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | @core a b z metas sg data calls runs run rest ih =>
    have next : Reached Percolator.Core.program core b :=
      BufferPools.Proofs.ShareCore.reached_then reached (.entry run (.nil _))
    obtain ⟨live, below, -⟩ :=
      (Core.Proofs.Never.reached_numbered Core.Proofs.Never.opsStep reached).markets dex mkt was
    have dexIs := Core.Proofs.Never.everyRecordNamesARealDex core dex mkt a reached (.inl was)
    rcases Core.Proofs.MarketEach.aMarketStaysUntilItHasEnded core dex mkt a b _ ⟨reached, dexIs, run⟩ was with
      ⟨stays, rules, -⟩ | ⟨-, empty⟩
    · have number := Core.Proofs.Never.counters_number rules
      have key : (marketAt b mkt).oracleAuth = (marketAt a mkt).oracleAuth := by rw [rules]
      obtain ⟨last, auth, price⟩ := ih next stays is (same.trans number.symm)
      refine ⟨last, auth.trans key, ?_⟩
      rcases price with later | ⟨slot, r, member, signer⟩
      · rcases one_price reached run was stays with first | ⟨slot, signer⟩
        · exact .inl ⟨later.1.trans first.1, later.2.1.trans first.2.1, later.2.2.1.trans first.2.2.1,
            later.2.2.2.trans first.2.2.2⟩
        · exact .inr ⟨later.2.1.trans slot, _, List.mem_cons_self, signer⟩
      · exact .inr ⟨slot.trans (entry_slot run), r, List.mem_cons_of_mem _ member, key ▸ signer⟩
    · have gone : ¬ MarketOf b core.progId dex mkt := fun there => by
        have size := there.2.1
        rw [empty] at size
        exact absurd size (by decide)
      have step : Core.Proofs.Never.LiveDex b core.progId dex ∧
          (marketAt a mkt).marketId < (dexAt b dex).nextMarketId := by
        have sane := Core.Proofs.Never.reached_sane Core.Proofs.Never.opsStep reached
        have one := (Core.Proofs.Never.opsStep core a b metas sg data calls reached sane.1 sane.2 run).1
        obtain ⟨now, up⟩ := one.dexes dex live
        exact ⟨now, UInt64.lt_of_lt_of_le below up⟩
      exact absurd same (gone_stays next rest step.1 step.2 gone is)
  | @other a b z p runs run rest ih =>
    have next : Reached Percolator.Core.program core b :=
      BufferPools.Proofs.ShareCore.reached_then reached (.entry run (.nil _))
    obtain ⟨stays, eq⟩ := other_market reached run was
    have done := ih next stays is (by rw [eq]; exact same)
    rw [eq, entry_slot run] at done
    exact done

/-! ### Step 2: the adapter's side stays -/
theorem adapter_stays {ada core : Deployment} {c c' : Chain} {e : TxEntry} {runs : List CoreRun} {a : Pubkey}
    (reached : Reached Percolator.Oracle.Adapter.dispatch ada c) (here : IsAdapter c ada.progId a)
    (step : Step ada core c e runs c') :
    Reached Percolator.Oracle.Adapter.dispatch ada c' ∧ IsAdapter c' ada.progId a ∧
      AdapterHistory.settings (adapterAt c' a) = AdapterHistory.settings (adapterAt c a) := by
  have path : ∃ seen, HistoryPath (EntryStep ada) c seen c' := by
    cases step with
    | crossMarginBuffer run _ _ => exact ⟨_, .entry run.step (.nil _)⟩
    | core _ _ forUs _ => exact ⟨_, forUs⟩
    | third forUs _ => exact ⟨_, .entry forUs (.nil _)⟩
  obtain ⟨seen, path⟩ := path
  obtain ⟨program, notSystem, c₀, history, fresh, before⟩ := reached
  exact ⟨⟨program, notSystem, c₀, _, fresh, Core.Proofs.Never.path_append before path⟩,
    Proofs.AdapterHistory.settingsStay ada c c' seen a program path here⟩

/-! ### Step 3: whoever signs with the market's key is the crank of this adapter -/
theorem only_its_crank {ada core : Deployment} {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} {dex mkt a : Pubkey} (fed : Fed ada core c dex mkt a)
    (run : EntryStepWhere ada (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) c')
    (signs : ∃ call ∈ calls, ∃ writable, call.hasAccount (marketAt c mkt).oracleAuth writable true) :
    ∃ d : Crank, Ran d ada c (.ours metas sg data calls) c' ∧ d.adapter.key = a ∧ d.market.key = mkt ∧
      d.core.key = core.progId ∧ Deployed d.core.key Percolator.Core.program d.cpi d.linked := by
  have adapterProgram : ada.entrypoint = Percolator.Oracle.Adapter.dispatch := fed.programs.1.1
  have coreProgram : core.entrypoint = Percolator.Core.program := fed.programs.2.1.1
  obtain ⟨call, member, writable, signer⟩ := signs
  -- only a Crank makes a call
  obtain ⟨d₀, ok₀, _, _, _, same₀⟩ :=
    AdapterHistory.callsOnlyInCrank adapterProgram run.step (List.ne_nil_of_mem member)
  obtain ⟨sameMetas, -, sameData, -⟩ := TxEntry.ours.inj same₀
  have enough : 4 ≤ metas.length := sameMetas ▸ d₀.enough
  have opcode : 0 < data.size ∧ byteArrayRead data 0 = 1 := sameData ▸ d₀.opcode
  -- the same instruction as an attempt that keeps the deployed `cpi`
  obtain ⟨cpi, linked, returns, post,
      deployed, policy, signedOk, bounds, unlinked, done, recorded, after, accepted⟩ := run
  let d : Crank :=
    { c := c, pid := ada.progId, sg := sg, ix := data, metas := metas, cpi := cpi, linked := linked,
      returns := returns, enough := enough, fits := bounds, opcode := opcode, policy := policy,
      unlinked := unlinked }
  have entryRun : Percolator.Oracle.Adapter.dispatch ACC_MEM_LO d.start = .ok () post := by
    exact (congrFun (congrFun adapterProgram ACC_MEM_LO) d.start).symm.trans done
  have ok : d.ok := ⟨post, entryRun, accepted⟩
  have committed : d.committed = c' := by
    unfold Attempt.committed
    rw [d.result_of_run entryRun accepted]
    exact after.symm
  have made_ : d.calls = calls := by
    unfold Attempt.calls
    rw [d.result_of_run entryRun accepted]
    exact recorded
  -- the signer of its call is `oracleAuth`
  obtain ⟨u, made, -, one, -, accounts, -⟩ := AdapterCrankPromises.asksCoreForThePrice d ok
  rw [made_] at one
  rw [one, List.mem_singleton] at member
  subst member
  unfold CpiCall.hasAccount at signer
  rw [accounts] at signer
  obtain ⟨x, listed, sameKey⟩ := List.mem_map.mp signer
  have authority : d.authority.key = (marketAt c mkt).oracleAuth := by
    simp only [AdapterCrank.Crank.asked, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact absurd (congrArg (·.2.2) sameKey) Bool.false_ne_true
    · exact pubkeyToBytes_injective (congrArg Prod.fst sameKey)
  have unsigned : (marketAt c mkt).oracleAuth ∉ sg := by
    intro inside
    rcases signedOk _ inside with ⟨-, onCurve⟩ | ⟨pda, -⟩
    · exact onCurve fed.alone.1
    · exact fed.alone.2.2.1 pda
  have allowed := (AdapterCrankPromises.whoCan.2 d).1 ok
  have itself : d.SignsAsItself := allowed.2.resolve_right fun h => by
    have inside : d.authority.key ∈ sg := h
    rw [authority] at inside
    exact unsigned inside
  have isA : d.adapter.key = a := by
    refine fed.own d.adapter.key d.adapter.before.pdaBump ?_
    rw [← authority]
    exact itself
  have before : d.adapter.before = adapterAt c a := by
    rw [← isA]
    rfl
  have named := allowed.1.2.2.2.2.1
  rw [before] at named
  have isCore : d.core.key = core.progId := (congrArg (·.1) named).symm.trans fed.names.1
  have isM : d.market.key = mkt := (congrArg (·.2.1) named).symm.trans fed.names.2.1
  refine ⟨d, ⟨ok, rfl, rfl, committed, by rw [made_]⟩, isA, isM, isCore, ?_⟩
  rw [isCore, ← coreProgram]
  exact deployed

/-! ### Step 4: the crank's call ran Core

The crank reads the unix time and signs with seeds that it names: `Handler.untimed_linked` turns its run into one of
`entry`, and `Handler.accepted_all` says what a linked callee did. -/
/-- The crank's call was made, to the program that the adapter names, and it wrote nothing before it. -/
theorem crank_accepted (d : Crank) (ok : d.ok) (linked : pubkeyToBytes d.core.key ∈ d.linked) :
    ∃ u, d.facts.decides = .ok u ∧ (d.market.key, true, false) ∈ d.asked ∧
      AcceptedAll d.cpi d.core.key (request u) d.asked d.pid [] d.c d.committed := by
  obtain ⟨unique, adapter, market, writable, same, u, decided⟩ :=
    (AdapterCrankPromises.did d ok).choose_spec.choose_spec.2.1
  obtain ⟨st, read⟩ := AdapterCrankPromises.read_ok d same
  obtain ⟨-, plan, -⟩ := AdapterCrankPromises.read_iff d read
  have program : (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 4 d.enough) 4).key
      Percolator.Oracle.updateCall.progSlot = d.core.key := rfl
  have timed : RanLinked d.linked d.cpi (Handler.entryTimed (fun now => adapterCrankHandler now.unixTime)
      Handler.getClockNow PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨post, run, accepted⟩ := ok
    have committed : d.committed = commitIx d.c d.metas d.sg post := by
      unfold Attempt.committed
      rw [Attempt.result_of_run _ run accepted]
    have calls : d.calls = post.cpiCalls := by
      unfold Attempt.calls
      rw [Attempt.result_of_run _ run accepted]
    rw [d.at_start AdapterCrankPromises.routedCrank] at run
    exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run,
      committed, calls.symm⟩
  have run := Handler.untimed_linked (fun now => adapterCrankHandler now.unixTime) d.fits timed
  have all := Handler.accepted_all (fun _ => adapterCrankHandler d.c.unixTimestamp) (AdapterCrankPromises.safe _)
    (AdapterCrankPromises.bounded _) (spec := Percolator.Oracle.updateCall) AdapterCrankPromises.sized
    (when_ := fun _ _ _ => true) (fun a slot new p => Percolator.Oracle.crank_after d.c.unixTimestamp a slot new p)
    rfl d.fits run d.enough read (plan.trans decided) rfl (by rw [program]; exact linked)
  dsimp only at all
  rw [program] at all
  exact ⟨u, decided, List.mem_cons_self, all⟩

theorem crank_runs_core (d : Crank) (ok : d.ok)
    (deployed : Deployed d.core.key Percolator.Core.program d.cpi d.linked) :
    ∃ u c₀ after, d.facts.decides = .ok u ∧ SameContents d.asked c₀ d.c ∧
      CalleeRan d.core.key Percolator.Core.program (request u) d.asked c₀ after ∧
      ((after.acctOrEmpty d.market.key).data.size = (d.c.acctOrEmpty d.market.key).data.size →
      (d.c.acctOrEmpty d.market.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
        CpiAccountSnapshot.of (d.committed.acctOrEmpty d.market.key) =
          CpiAccountSnapshot.of (after.acctOrEmpty d.market.key)) := by
  obtain ⟨u, decided, listed, all⟩ := crank_accepted d ok deployed.1
  obtain ⟨c₁, c₀, after, wrote, held, -, called, holds⟩ := all.ran deployed
  have untouched : ∀ k, c₁.acctOrEmpty k = d.c.acctOrEmpty k := fun k => wrote.others k (fun h => nomatch h)
  refine ⟨u, c₀, after, decided, fun a member => ?_, called, fun size small => ?_⟩
  · exact (held a member).trans (by rw [untouched])
  · exact holds d.market.key false listed (by rw [untouched]; exact size) (by rw [untouched]; exact small)

/-! ### Step 5: what Core does with that call

Nothing about the slot here: step 1 gives it.
-/
theorem core_takes_price {core mkt authority : Pubkey} {u : UInt64} {c c' : Chain}
    (ran : CalleeRan core Percolator.Core.program (request u) [(mkt, true, false), (authority, false, true)] c c') :
    (marketAt c' mkt).markPrice = u ∧ (c'.acctOrEmpty mkt).data.size = (c.acctOrEmpty mkt).data.size := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, data, -, bounds, run, accepted, rfl⟩ := ran
  obtain ⟨priceIs, long, byte⟩ := BufferPools.Proofs.WithdrawArrives.askedIs data
  let d : Core.Audit.Cranks.Price :=
    ⟨c, core, signers, ix, metasOf [(mkt, true, false), (authority, false, true)], inner, linked, returns,
      (by decide : 2 ≤ 2), bounds, ⟨long, byte⟩, policy, unlinked⟩
  have entry : Percolator.Core.program ACC_MEM_LO d.start = .ok () post := run
  have ok : d.ok := ⟨post, entry, accepted⟩
  have committed : d.committed = commitIx c d.metas signers post := by
    unfold Attempt.committed
    rw [d.result_of_run entry accepted]
  obtain ⟨_, -, effect, ⟨live, only, size⟩, -⟩ := Core.Audit.Cranks.price_written d ok
  have stays : (d.after.acctOrEmpty mkt).lamports ≠ 0 := fun none =>
    live ((congrArg (·.lamports) only).symm.trans none)
  have new : d.mkt.new = d.committed.acctOrEmpty mkt := d.after_survivor ok stays
  rw [new] at size
  rw [show metasOf [(mkt, true, false), (authority, false, true)] = d.metas from rfl, ← committed]
  refine ⟨?_, size⟩
  have read : marketAt d.committed mkt = d.mkt.after := by
    change _ = Percolator.Rec.Market.readBytes d.mkt.new.data
    rw [new]
    rfl
  rw [read, effect]
  exact priceIs

/-! ### The steps give the goals (proved) -/

/-- Core's view of any step. -/
theorem core_view {ada core : Deployment} {c c' : Chain} {e : TxEntry} {runs : List CoreRun}
    (step : Step ada core c e runs c') : CoreRuns core c runs c' := by
  cases step with
  | crossMarginBuffer _ forCore _ => exact forCore
  | core run _ _ _ => exact .core run (.nil _)
  | third _ forCore => exact .other forCore (.nil _)

theorem thePriceIsTheFeeds : ThePriceIsTheFeeds := by
  intro ada core c c' dex mkt a e runs fed step is same
  obtain ⟨-, -, price⟩ := core_runs_price fed.programs.2.1 (core_view step) fed.market is same
  rcases price with unchanged | ⟨slot, r, member, signer⟩
  · exact .inl unchanged
  cases step with
  | core _ unsigned _ _ =>
    simp only [List.mem_singleton] at member
    subst member
    exact absurd fed.alone.2.1 (unsigned _ signer)
  | third _ _ => exact absurd member List.not_mem_nil
  | crossMarginBuffer run _ signed =>
    refine .inr ?_
    obtain ⟨d, ran, isA, isM, isCore, deployed⟩ :=
      only_its_crank fed run (signed r member _ signer fed.alone.2.1)
    obtain ⟨u, c₀, after, decided, held, called, written⟩ := crank_runs_core d ran.1 deployed
    obtain ⟨mark, size⟩ := core_takes_price called
    have listed : (d.market.key, true, false) ∈ d.asked := by
      unfold AdapterCrank.Crank.asked
      exact List.mem_cons_self
    have start := held _ listed
    have data : (c₀.acctOrEmpty d.market.key).data = (d.c.acctOrEmpty d.market.key).data := by
      have := congrArg (fun s => s.data) start
      simp only [CpiAccountSnapshot.of] at this
      exact ByteArray.ext (Array.toList_inj.mp this)
    have end_ := written (size.trans (congrArg ByteArray.size data))
      (by rw [ran.2.2.1, isM, fed.market.2.1]; decide)
    have after_data : (d.committed.acctOrEmpty d.market.key).data = (after.acctOrEmpty d.market.key).data := by
      have := congrArg (fun s => s.data) end_
      simp only [CpiAccountSnapshot.of] at this
      exact ByteArray.ext (Array.toList_inj.mp this)
    have new : marketAt after d.market.key = marketAt c' mkt := by
      unfold marketAt
      rw [← after_data, ran.2.2.2.1, isM]
    rw [new] at mark
    exact ⟨d, u, ran, isA, isM, decided, mark, slot⟩

theorem itStaysFed : ItStaysFed := by
  intro ada core c c' dex mkt a e runs fed step is same
  obtain ⟨reachedCore, auth, -⟩ := core_runs_price fed.programs.2.1 (core_view step) fed.market is same
  obtain ⟨reachedAda, here, settings⟩ := adapter_stays fed.programs.1 fed.adapter step
  have field {α : Type} (f : Percolator.Oracle.Rec.Adapter → α)
      (kept : ∀ x, f (AdapterHistory.settings x) = f x) : f (adapterAt c' a) = f (adapterAt c a) := by
    rw [← kept (adapterAt c' a), settings, kept]
  have p := field (·.percProg) (fun _ => rfl)
  have m := field (·.market) (fun _ => rfl)
  have x := field (·.dex) (fun _ => rfl)
  have i := field (·.marketId) (fun _ => rfl)
  have b := field (·.pdaBump) (fun _ => rfl)
  refine ⟨⟨reachedAda, reachedCore, fed.programs.2.2⟩, is, here, ?_, ?_, ?_, ?_⟩
  · rw [p, m, x, i, same]
    exact fed.names
  · rw [b, auth]
    exact fed.key
  · rw [auth]
    exact fed.alone
  · rw [auth]
    exact fed.own

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.PriceFromTheFeed."

end Percolator.Oracles.Proofs.PriceFromTheFeed
