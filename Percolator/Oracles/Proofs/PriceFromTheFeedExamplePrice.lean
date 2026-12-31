import Percolator.Oracles.Proofs.PriceFromTheFeedExampleCrank

/-!
# A Step in which the price moves

The Crank of `PriceFromTheFeedExampleCrank` is a `Step` of the history from `ready`, with one instruction of the real
Core in it. The market that it leaves has the price of the slot of the Crank. So the premises of the goals also hold
together for a step in which something happens.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.PriceFromTheFeed.Example

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.Core
open Percolator.Core.Audit Percolator.Oracles.Audit Percolator.Oracles.Audit.AdapterHistory
open Percolator.Oracles.Audit.PriceFromTheFeed
open Percolator.Oracles.Audit.AdapterCrank (Crank)
open Percolator.Core.Audit.Cranks (Price)
open Percolator.BufferPools.Audit.ShareValue (Step CoreRun CoreRuns)
open Percolator.Core.Proofs.Story (dex market vault otherVault)
open Percolator.Oracles.Proofs.AdapterRuns (pid adapter authority)
open Percolator.Oracles.Proofs.AdapterCrankReal (update)

theorem priceOk : priceCall.ok := (Percolator.Core.Audit.Cranks.price_works _ marketLimits).mpr priceAllowed

/-- The market is the only account that the price instruction writes. -/
theorem onlyMarket (k : Pubkey) (other : k ≠ market) : priceCall.committed.accts k = ready.accts k := by
  obtain ⟨post, done, accepted⟩ := priceOk
  have committed : priceCall.committed = commitIx ready priceCall.metas [authority] post := by
    unfold Attempt.committed
    rw [priceCall.result_of_run done accepted]
    rfl
  rw [committed]
  rcases commitIx_accts_cases ready priceCall.metas [authority] post k with same | ⟨j, hj, key, writable, -⟩
  · exact same
  · exfalso
    unfold metaIsWritable at writable
    obtain ⟨m, member, both⟩ := List.any_eq_true.mp writable
    rw [Bool.and_eq_true] at both
    have is : m.key = k := beq_iff_eq.mp both.1
    have only : ∀ m ∈ priceCall.metas, m.isWritable = true → m.key = market := by
      intro m member writes
      change m ∈ metasOf (Percolator.Core.Audit.PriceAnswers.asked market authority) at member
      simp only [metasOf, Percolator.Core.Audit.PriceAnswers.asked, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rfl
      · cases writes
    exact other (is ▸ only m member both.2)

/-- What the price instruction leaves in the market. -/
theorem priceLeaves : (priceCall.committed.acctOrEmpty market).lamports ≠ 0 ∧
    (priceCall.committed.acctOrEmpty market).executable = false ∧
    (priceCall.committed.acctOrEmpty market).owner = coreId ∧
    (priceCall.committed.acctOrEmpty market).data.size = (ready.acctOrEmpty market).data.size ∧
    IsRecord (priceCall.committed.acctOrEmpty market) coreId Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
    (marketAt priceCall.committed market).marketId = (marketAt ready market).marketId ∧
    (marketAt priceCall.committed market).dex = dex ∧
    (marketAt priceCall.committed market).lastOracleSlot = 1001 ∧
    (marketAt priceCall.committed market).markPrice = update := by
  obtain ⟨effect, only, record, -⟩ := Percolator.Core.Audit.Cranks.price_effect _ marketLimits priceOk
  have lamports : priceCall.mkt.new.lamports = priceCall.mkt.old.lamports := congrArg (·.lamports) only.2.1
  have after : priceCall.after = removeEmptied priceCall.c priceCall.committed := by
    obtain ⟨post, done, accepted⟩ := priceOk
    unfold Attempt.after
    rw [priceCall.result_of_run done accepted]
  have new : priceCall.mkt.new = priceCall.committed.acctOrEmpty market := by
    change priceCall.after.acctOrEmpty market = _
    rw [after]
    refine Percolator.Core.Proofs.PriceAnswers.of_lives ?_
    rw [← after]
    change priceCall.mkt.new.lamports ≠ 0
    rw [lamports]
    exact only.1
  have old : priceCall.mkt.old = ready.acctOrEmpty market := rfl
  have plain : priceCall.mkt.new.executable = false := by
    rw [show priceCall.mkt.new.executable = priceCall.mkt.old.executable from congrArg (·.executable) only.2.1, old,
      marketReady]
    rfl
  have is : marketAt priceCall.committed market = priceCall.mkt.after := by
    change Percolator.Rec.Market.readBytes (priceCall.committed.acctOrEmpty market).data =
      Percolator.Rec.Market.readBytes priceCall.mkt.new.data
    rw [new]
  have was : priceCall.mkt.before = marketAt ready market := rfl
  have slot : priceCall.c.slot = 1001 := by
    change ready.slot = 1001
    decide +kernel
  refine ⟨?_, new ▸ plain, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← new, lamports]
    exact only.1
  · rw [← new]
    exact record.2.1
  · rw [← new, ← old]
    exact only.2.2
  · rw [← new]
    exact record
  · rw [is, effect, ← was]
  · rw [is, effect, was]
    exact marketDex
  · rw [is, effect]
    exact slot
  · rw [is, effect]
    change byteArrayReadU64 priceCall.ix 1 = update
    decide +kernel

theorem priceStep : EntryStep core ready (.ours priceCall.metas [authority] priceCall.ix priceCall.calls)
    priceCall.committed := by
  obtain ⟨post, done, accepted⟩ := priceOk
  have committed : priceCall.committed = commitIx ready priceCall.metas [authority] post := by
    unfold Attempt.committed
    rw [priceCall.result_of_run done accepted]
    rfl
  have calls : priceCall.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [priceCall.result_of_run done accepted]
  rw [committed, calls]
  refine .ours (cpi := priceCall.cpi) (linked := priceCall.linked) (returns := priceCall.returns) priceCall.policy
    ?_ priceCall.fits priceCall.unlinked done rfl accepted
  intro k member
  obtain rfl := List.mem_singleton.mp member
  have off : ConcreteIsOffCurvePda authority := by
    unfold ConcreteIsOffCurvePda
    decide +kernel
  refine .inr ⟨?_, off⟩
  change ¬ (authority = vault ∨ authority = otherVault)
  decide

theorem there {c : Chain} {k : Pubkey} (live : (c.acctOrEmpty k).lamports ≠ 0) :
    c.accts k = some (c.acctOrEmpty k) := by
  unfold Chain.acctOrEmpty at live ⊢
  cases is : c.accts k with
  | none => simp [is] at live
  | some a => rfl

/-- **The price moves in a Step** with all the premises of the goals: the adapter's Crank, with the real Core behind
it. The market that it leaves has the price of the feed and of the slot of the Crank; before, it had another price, of
an older slot. -/
theorem priceMoves (own : ∀ b bump, IsProgramAddress (AdapterInit.seeds b) bump ada.progId authority → b = adapter) :
    Fed ada core ready dex market adapter ∧
    ∃ d : Crank, d.ok ∧ d.adapter.key = adapter ∧ d.market.key = market ∧
    Step ada core ready (.ours d.metas d.sg d.ix d.calls)
      [⟨ready, d.committed, priceCall.metas, [authority]⟩] d.committed ∧
    MarketOf d.committed core.progId dex market ∧
    (marketAt d.committed market).marketId = (marketAt ready market).marketId ∧
    (marketAt d.committed market).lastOracleSlot = 1001 ∧ (marketAt ready market).lastOracleSlot = 1000 ∧
    (marketAt d.committed market).markPrice = update ∧ (marketAt ready market).markPrice ≠ update := by
  refine ⟨fed own, ?_⟩
  obtain ⟨d, was, by_, adapterIs, marketIs, decided_, ok, deployed, coreIs, metas, sg, back⟩ := crank
  obtain ⟨post, done, accepted⟩ := id ok
  have committed : d.committed = commitIx ready crankMetas [] post := by
    unfold Attempt.committed
    rw [d.result_of_run done accepted]
    change commitIx d.c d.metas d.sg post = _
    rw [was, metas, sg]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [d.result_of_run done accepted]
  obtain ⟨u, made, decides, -, -, one, is, wrote⟩ := Percolator.Oracles.Proofs.AdapterCrankPromises.did d ok
  obtain rfl : update = u := Except.ok.inj (decided_.symm.trans decides)
  rw [was, by_, marketIs] at wrote
  -- what Core left in the market came back
  have written : CpiAccountSnapshot.of (d.committed.acctOrEmpty market) =
      CpiAccountSnapshot.of (priceCall.committed.acctOrEmpty market) := by
    obtain ⟨u, decides', -, c₁, mem, inv, mem', wrote', shown, run, returned⟩ :=
      crank_accepted d ok (coreIs.symm ▸ deployed.1)
    obtain rfl : update = u := Except.ok.inj (decided_.symm.trans decides')
    rw [coreIs] at shown
    exact back _ mem inv mem' (shown.of_same (fun k => wrote'.others k (fun h => nomatch h)) wrote'.sysvars.symm) run
      returned
  obtain ⟨live, plain, owner, -, record, number, dex_, slot, mark⟩ := priceLeaves
  have plain' : (d.committed.acctOrEmpty market).executable = false := by
    rw [committed]
    have old : (ready.acctOrEmpty market).executable = false := by
      rw [marketReady]
      rfl
    unfold Chain.acctOrEmpty
    rcases commitIx_accts_cases ready crankMetas [] post market with same | ⟨j, hj, key, -, -, entry⟩
    · rw [same]
      exact old
    · rw [entry]
      have one : j = 1 := by
        have small : j < 4 := hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact absurd (show adapter = market from key) (by decide)
        · rfl
        · exact absurd (show authority = market from key) (by decide)
        · exact absurd (show coreId = market from key) (by decide)
      subst one
      have flag : ((txAccSpecs ready crankMetas [])[1]'(by
          rw [txAccSpecs_length]
          decide)).isExecutable = 0 := by decide +kernel
      show (((txAccSpecs ready crankMetas [])[1]'(by
          rw [txAccSpecs_length]
          decide)).isExecutable != 0) = false
      rw [flag]
      rfl
  have entry : d.committed.acctOrEmpty market = priceCall.committed.acctOrEmpty market := by
    have key := (LeanSVM.Verify.HandlerCpiWriteback.acctOrEmpty_key d.committed market).trans
      (LeanSVM.Verify.HandlerCpiWriteback.acctOrEmpty_key priceCall.committed market).symm
    have lamports := congrArg (·.lamports) written
    have owners := congrArg (·.owner) written
    have data := congrArg (·.data) written
    have executable := plain'.trans plain.symm
    simp only [CpiAccountSnapshot.of] at lamports owners data
    have owners := pubkeyToBytes_injective owners
    have data := ByteArray.ext (Array.toList_inj.mp data)
    revert key lamports owners data executable
    cases d.committed.acctOrEmpty market
    cases priceCall.committed.acctOrEmpty market
    rintro rfl rfl rfl rfl rfl
    rfl
  -- so the Crank leaves exactly the chain of the price instruction
  have every : d.committed.accts = priceCall.committed.accts := by
    funext k
    by_cases here : k = market
    · subst here
      rw [there (show (d.committed.acctOrEmpty market).lamports ≠ 0 by rw [entry]; exact live), there live, entry]
    rw [onlyMarket k here]
    cases old : ready.accts k with
    | some a => exact wrote.kept k a old (fun h => nomatch h) (fun h => here (List.mem_singleton.mp h))
    | none =>
      rw [committed]
      rcases commitIx_accts_cases ready crankMetas [] post k with same | ⟨j, hj, key, writable, -⟩
      · rw [same, old]
      · exfalso
        have small : j < 4 := hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · rw [show k = adapter from key.symm, there adapterReady.1.1] at old
          cases old
        · exact here key.symm
        · rw [show k = authority from key.symm] at writable
          exact absurd writable (by decide +kernel)
        · rw [show k = coreId from key.symm] at writable
          exact absurd writable (by decide +kernel)
  have same : d.committed = priceCall.committed := by
    obtain ⟨post', done', accepted'⟩ := priceOk
    have other : priceCall.committed = commitIx ready priceCall.metas [authority] post' := by
      unfold Attempt.committed
      rw [priceCall.result_of_run done' accepted']
      rfl
    rw [committed, other] at every ⊢
    unfold commitIx at every ⊢
    dsimp only at every ⊢
    congr 1
  have marketSame : marketAt d.committed market = marketAt priceCall.committed market := by rw [same]
  have run1 : EntryStep core ready (.ours priceCall.metas [authority] priceCall.ix priceCall.calls) d.committed := by
    rw [same]
    exact priceStep
  refine ⟨d, ok, adapterIs, marketIs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine .crossMarginBuffer ?_ (.core run1 (.nil _)) ?_
    · have after : d.committed = commitIx d.c d.metas d.sg post := by rw [committed, was, metas, sg]
      have start : d.start = { serializeTxWithCpi ready d.metas d.sg d.ix d.pid d.cpi with
          linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } := by
        rw [← was]
        rfl
      have run := done
      rw [start] at run
      rw [by_] at run
      refine ⟨d.cpi, d.linked, d.returns, post, ?_, by_ ▸ d.policy, ?_, was ▸ d.fits, d.unlinked, run, calls.symm,
        was ▸ after, by rw [show ada.progId = d.pid from by_.symm, ← was]; exact accepted⟩
      · show Deployed coreId Percolator.Core.program d.cpi d.linked
        exact deployed
      · rw [sg]
        intro k member
        cases member
    · intro r member k signer pda
      obtain rfl := List.mem_singleton.mp member
      obtain rfl := List.mem_singleton.mp signer
      refine ⟨made, one ▸ List.mem_singleton_self made, false, ?_⟩
      unfold CpiCall.hasAccount
      rw [is.2.1]
      exact .tail _ (by
        rw [show d.authority.key = authority by
          change (d.metas[2]'_).key = authority
          simp only [metas]
          rfl]
        exact .head _)
  · rw [same]
    exact ⟨owner, record.2.2.1, record.2.2.2, dex_⟩
  · rw [marketSame]
    exact number
  · rw [marketSame]
    exact slot
  · rw [marketBytes]
    decide +kernel
  · rw [marketSame]
    exact mark
  · rw [marketBytes]
    decide +kernel

#print axioms priceMoves
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.PriceFromTheFeed.Example."

end Percolator.Oracles.Proofs.PriceFromTheFeed.Example
