import Percolator.BufferPools.Proofs.ShareStorySteps
import Percolator.BufferPools.Proofs.WithdrawRealCore

/-!
# The premises of sentences 8 and 9 of the page `ShareValue` hold together

In the history of `ShareStory`, after both deposits, the saver withdraws 400 from the cross-margin buffer pool twice,
with the real Core.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareRunExample
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.BufferPools.Audit
open Percolator.BufferPoolsModule (PoolKind)
open Percolator.BufferPoolsModule.Rec (Pool Receipt)
open Percolator.Core.Proofs.Story Percolator.BufferPools.Proofs.ShareStory
open Percolator.BufferPools.Audit.ShareValue (Run Pooled)

def metas : List TxAccMeta :=
  [⟨crossMarginBufferKey, true⟩, ⟨crossMarginBufferShares, true⟩, ⟨saver, false⟩, ⟨dex, false⟩, ⟨market, true⟩,
      ⟨poolTokens, true⟩,
    ⟨mint, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩, ⟨program, false⟩]
def packet : ByteArray :=
  ⟨(PoolKind.crossMarginBuffer.withdrawOp :: (u64ToLeBytes 400000000 ++ u64ToLeBytes 400000000)).toArray⟩

def base (w : World) (small : Small w) : Audit.Withdraw .crossMarginBuffer where
  c := chain w
  pid := crossMarginFunder
  sg := [saver]
  ix := packet
  metas := metas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m _ =>
    Nat.le_trans (size_le small m.key) (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- A call with a Core that runs the real program. The call is a variable here, so that nothing unfolds its chain. -/
theorem with_core (b : Audit.Withdraw .crossMarginBuffer) (may : b.Allowed) (ready : WithdrawRealCore.Ready b)
    (natives : ∀ k ∈ [b.vault.key, b.dest.key], (b.c.acctOrEmpty k).splIsNative = 0)
    (notToken : b.core.key ≠ splTokenProgId) (notSystem : b.core.key ≠ systemProgId)
    (ownerless : ∀ k ∈ [b.mkt.key, b.dest.key, b.vault.key], (b.c.acctOrEmpty k).owner ≠ b.pid)
    (unlinked : PinnedUnlinked [pubkeyToBytes b.core.key]) :
    ∃ d : Audit.Withdraw .crossMarginBuffer, d.ok ∧ d.CoreIsDeployed ∧ d.c = b.c ∧ d.pid = b.pid ∧ d.sg = b.sg ∧
      d.ix = b.ix ∧ d.metas = b.metas := by
  obtain ⟨policy, deployed, accepts⟩ :=
    WithdrawRealCore.premises_together b may ready natives notToken notSystem ownerless
  let d : Audit.Withdraw .crossMarginBuffer :=
    { b with
      cpi := WithdrawRealCore.answering _ may ready natives
      linked := [pubkeyToBytes b.core.key]
      policy := policy
      unlinked := unlinked }
  have same := WithdrawRealCore.same_rules b d.cpi d.linked policy d.unlinked
  have may' : d.Allowed := same.1 may
  have would' : d.CoreWouldPay := WithdrawRealCore.would_of d may' ready
  have request : d.request = b.request := by
    have payout : d.payout = b.payout := same.2.symm
    unfold Audit.Withdraw.request
    rw [payout]
  have answers : d.CoreAnswers := fun c₁ ⟨clock, others, sizes⟩ _ _ => by
    rw [request]
    exact accepts c₁ clock others sizes
  exact ⟨d, WithdrawRealCore.succeeds d may' would' answers, deployed, rfl, rfl, rfl, rfl, rfl⟩

theorem leaves (w : World) (small : Small w) (may : (base w small).Allowed)
    (ready : WithdrawRealCore.Ready (base w small))
    (natives : ∀ k ∈ [vault, poolTokens], ((chain w).acctOrEmpty k).splIsNative = 0)
    (ownerless : ∀ k ∈ [market, poolTokens, vault], ((chain w).acctOrEmpty k).owner ≠ crossMarginFunder) :
    ∃ d : Audit.Withdraw .crossMarginBuffer, d.ok ∧ d.CoreIsDeployed ∧ d.c = chain w ∧ d.pid = crossMarginFunder ∧
        d.sg = [saver] ∧
      d.ix = packet ∧ d.metas = metas :=
  with_core (base w small) may ready natives (show program ≠ splTokenProgId by decide)
    (show program ≠ systemProgId by decide) ownerless (show PinnedUnlinked [pubkeyToBytes program] by
      unfold PinnedUnlinked
      decide +kernel)

def once : World := { bankruptcyBacked with
    crossMarginBufferPool := crossMarginBufferPoolOf 1200000000
    crossMarginBufferReceipt := receiptOf [(16, 2519544817045158905), (24, 7500280602427027394), (32,
        15521518179844873505),
      (40, 15478295245594853938)] 1199999000
    market := marketOf 1 [
      (288, 1000), (296, 4611686018427387904), (304, 4611686018427387904), (312, 4611686018427387904),
      (368, 1200000000), (392, 100000000)]
    vault := tokensOf vault 4910000000
    poolHas := 3700000000 }

theorem small_once : Small once := small_of (by decide +kernel)

theorem allowed_bankruptcyBacked : (base bankruptcyBacked small_bankruptcyBacked).Allowed := by
  have nodup : (metas.map TxAccMeta.key).Nodup := by decide +kernel
  have gate : (base bankruptcyBacked small_bankruptcyBacked).PoolCanSign := by
    unfold Audit.Withdraw.PoolCanSign DslPdaExt.IsProgramAddress
    decide +kernel
  have formed : (base bankruptcyBacked small_bankruptcyBacked).WellFormed := by
    have once_ : (base bankruptcyBacked small_bankruptcyBacked).Distinct := nodup
    revert gate once_
    unfold Audit.Withdraw.WellFormed IsRecord
    intro gate once_
    exact ⟨rfl, by decide +kernel, once_, .head _, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, gate, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  refine ⟨formed, ?_, ?_, ?_, ?_⟩
  · unfold Audit.Withdraw.MarketLives IsMarketOf
    decide +kernel
  · unfold Audit.Withdraw.Due
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem allowed_once : (base once small_once).Allowed := by
  have nodup : (metas.map TxAccMeta.key).Nodup := by decide +kernel
  have gate : (base once small_once).PoolCanSign := by
    unfold Audit.Withdraw.PoolCanSign DslPdaExt.IsProgramAddress
    decide +kernel
  have formed : (base once small_once).WellFormed := by
    have once_ : (base once small_once).Distinct := nodup
    revert gate once_
    unfold Audit.Withdraw.WellFormed IsRecord
    intro gate once_
    exact ⟨rfl, by decide +kernel, once_, .head _, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, gate, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  refine ⟨formed, ?_, ?_, ?_, ?_⟩
  · unfold Audit.Withdraw.MarketLives IsMarketOf
    decide +kernel
  · unfold Audit.Withdraw.Due
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem ready_bankruptcyBacked : WithdrawRealCore.Ready (base bankruptcyBacked small_bankruptcyBacked) := by
  unfold WithdrawRealCore.Ready
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsRecord
    decide +kernel
  · unfold IsRecord
    decide +kernel
  all_goals
    first
      | decide +kernel
      | (refine ⟨fun _ => by decide +kernel, fun h => ?_, fun h => ?_⟩ <;>
           first
           | (cases h; done)
           | (unfold Core.Audit.PotPayout.Countable; decide +kernel)
           | exact ⟨by decide +kernel, by decide +kernel⟩)
      | (refine ⟨?_, show ed25519IsOffCurve vault = true by decide +kernel, by decide +kernel⟩
         constructor
         all_goals decide +kernel)

theorem ready_once : WithdrawRealCore.Ready (base once small_once) := by
  unfold WithdrawRealCore.Ready
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsRecord
    decide +kernel
  · unfold IsRecord
    decide +kernel
  all_goals
    first
      | decide +kernel
      | (refine ⟨fun _ => by decide +kernel, fun h => ?_, fun h => ?_⟩ <;>
           first
           | (cases h; done)
           | (unfold Core.Audit.PotPayout.Countable; decide +kernel)
           | exact ⟨by decide +kernel, by decide +kernel⟩)
      | (refine ⟨?_, show ed25519IsOffCurve vault = true by decide +kernel, by decide +kernel⟩
         constructor
         all_goals decide +kernel)

theorem first : ∃ d : Audit.Withdraw .crossMarginBuffer, d.ok ∧ d.CoreIsDeployed ∧ d.c = chain bankruptcyBacked ∧
    d.pid = crossMarginFunder ∧
    d.sg = [saver] ∧ d.ix = packet ∧ d.metas = metas :=
  leaves bankruptcyBacked small_bankruptcyBacked allowed_bankruptcyBacked ready_bankruptcyBacked (by decide +kernel)
    (by decide +kernel)

theorem second : ∃ d : Audit.Withdraw .crossMarginBuffer, d.ok ∧ d.CoreIsDeployed ∧ d.c = chain once ∧
    d.pid = crossMarginFunder ∧
    d.sg = [saver] ∧ d.ix = packet ∧ d.metas = metas :=
  leaves once small_once allowed_once ready_once (by decide +kernel) (by decide +kernel)

/-- The first call leaves the world `once`. -/
theorem first_leaves (d : Audit.Withdraw .crossMarginBuffer) (ok : d.ok) (deployed : d.CoreIsDeployed)
    (from_ : d.c = chain bankruptcyBacked) (data : d.ix = packet) (listed : d.metas = metas) :
    d.committed = chain once := by
  have key (i : Fin 10) : d.key i = (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_refl 10))).key := by
    unfold Attempt.key
    simp only [listed]
    rfl
  have kPool : d.pool.key = crossMarginBufferKey := key 0
  have kReceipt : d.receipt.key = crossMarginBufferShares := key 1
  have kMkt : d.mkt.key = market := key 4
  have kDest : d.dest.key = poolTokens := key 5
  have kVault : d.vault.key = vault := key 7
  have old (k : Pubkey) (a : ChainAcct) (is : a ∈ allAccounts bankruptcyBacked) (same : a.key = k) :
      d.c.acctOrEmpty k = a := by
    rw [from_, ← same]; exact holds is
  have poolOld : d.pool.old = (crossMarginBufferPoolOf 1600000000).at_ crossMarginBufferKey := by
    change d.c.acctOrEmpty d.pool.key = _
    rw [kPool]
    refine old _ _ ?_ rfl
    change _ ∈ allAccounts bankruptcyBacked
    simp [allAccounts, bankruptcyBacked, bankruptcyBufferShared, crossMarginBacked, crossMarginBufferShared]
  have receiptOld : d.receipt.old = bankruptcyBacked.crossMarginBufferReceipt.at_ crossMarginBufferShares := by
    change d.c.acctOrEmpty d.receipt.key = _
    rw [kReceipt]; exact old _ _ (by simp [allAccounts]) rfl
  have mktOld : d.mkt.old = bankruptcyBacked.market.at_ market := by
    change d.c.acctOrEmpty d.mkt.key = _
    rw [kMkt]; exact old _ _ market_in rfl
  have payout : d.payout = 400000000 := by
    have s : d.shares = 400000000 := by unfold Audit.Withdraw.shares; rw [data]; decide +kernel
    have c : d.cash = 1600000000 := by
      change cashIn .crossMarginBuffer (Percolator.Rec.Market.readBytes d.mkt.old.data) = _
      rw [mktOld]; decide +kernel
    have t : d.total = 1600000000 := by
      change (Pool.readBytes d.pool.old.data).totalShares.toNat = _
      rw [poolOld]; decide +kernel
    have w : ¬ d.waits := by
      intro w
      apply w
      change (Pool.readBytes d.pool.old.data).withdrawDelaySlots = 0
      rw [poolOld]; decide +kernel
    rw [WithdrawPromises.payout_eq, ite_eq_right w, s, c, t]
  -- the two records of the program
  have recs := WithdrawPromises.records d ok
  have fewer := (WithdrawPromises.poolHasFewer d ok).2.2.2
  have has := (WithdrawPromises.receiptHasFewer d ok).2.2.1
  have poolNow : d.committed.acctOrEmpty crossMarginBufferKey =
      once.crossMarginBufferPool.at_ crossMarginBufferKey := by
    rw [← kPool]
    have surv : d.pool.new = d.pool.committed := d.after_survivor ok fewer.1
    change d.pool.committed = _
    rw [← surv, recs.1, poolOld, kPool]
    have v : d.pool.before.totalShares - byteArrayReadU64 d.ix 1 = 1200000000 := by
      change (Pool.readBytes d.pool.old.data).totalShares - byteArrayReadU64 d.ix 1 = _
      rw [poolOld, data]; decide +kernel
    rw [v]
    exact accounts_eq rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have receiptNow : d.committed.acctOrEmpty crossMarginBufferShares =
      once.crossMarginBufferReceipt.at_ crossMarginBufferShares := by
    rw [← kReceipt]
    have surv : d.receipt.new = d.receipt.committed := d.after_survivor ok has.1
    change d.receipt.committed = _
    rw [← surv, recs.2]
    unfold WithdrawPromises.receiptFields
    have v : WithdrawAllowed.view d = BufferPoolsModule.WithdrawV.mk 400000000 400000000 1599999000 1600000000
        1600000000 0 0 1000 0 0 0 1599999000 := by
      have rb : d.receipt.before = Receipt.readBytes bankruptcyBacked.crossMarginBufferReceipt.data := by
        change Receipt.readBytes d.receipt.old.data = _
        rw [receiptOld]; rfl
      have pb : d.pool.before = Pool.readBytes (crossMarginBufferPoolOf 1600000000).data := by
        change Pool.readBytes d.pool.old.data = _
        rw [poolOld]; rfl
      unfold WithdrawAllowed.view
      rw [rb, pb, data, mktOld]
      simp only [BufferPoolsModule.WithdrawV.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals decide +kernel
    rw [v]
    simp only [show d.receipt.before = Receipt.readBytes d.receipt.old.data from rfl, receiptOld, data, kReceipt]
    exact accounts_eq rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have arrives := WithdrawArrives.payoutArrives d ok deployed
  have moved := arrives.1
  rw [kVault, kDest, payout] at moved
  have tokensNow : d.committed.acctOrEmpty poolTokens = (tokensOf saver once.poolHas).at_ poolTokens ∧
      d.committed.acctOrEmpty vault = once.vault.at_ vault := by
    have source : d.c.acctOrEmpty vault = (tokensOf vault 5310000000).at_ vault := old _ _ vault_in rfl
    have dest : d.c.acctOrEmpty poolTokens = (tokensOf saver 3300000000).at_ poolTokens := old _ _ poolTokens_in rfl
    have left_ := moved.left
    have arrived := moved.arrived
    rw [source, show ((tokensOf vault 5310000000).at_ vault).splAmount = _ from token_amount _ _] at left_
    rw [dest, show ((tokensOf saver 3300000000).at_ poolTokens).splAmount = _ from token_amount _ _] at arrived
    have plain := token_plain vault 5310000000 vault
    rw [← source] at plain
    have amt : (UInt64.ofNat 400000000).toNat = 400000000 := by decide
    rw [amt] at left_ arrived
    have first := token_now source (moved.sourceByOwner plain.2) (m := 4910000000) (UInt64.toNat_inj.mp (by
      have a : (5310000000 : UInt64).toNat = (4910000000 : UInt64).toNat + 400000000 := by decide
      exact Nat.add_right_cancel (left_.trans a)))
    have second := token_now dest moved.destinationBytes (m := 3700000000) (UInt64.toNat_inj.mp (by
      have a : (3300000000 : UInt64).toNat + 400000000 = (3700000000 : UInt64).toNat := by decide
      exact arrived.trans a))
    exact ⟨second, first⟩
  have marketNow : d.committed.acctOrEmpty market = once.market.at_ market := by
    have is := WithdrawArrives.marketStays d ok deployed
    rw [kMkt] at is
    have core : d.core.key = program := key 9
    have dk : d.dex.key = dex := key 3
    rw [core, dk] at is
    have owner : (d.committed.acctOrEmpty market).owner = program ∧
        (d.committed.acctOrEmpty market).lamports = d.mkt.old.lamports := by
      obtain ⟨c₀, after, run, holds_⟩ := WithdrawArrives.coreRan d ok deployed
      have request : d.request = Percolator.Core.Audit.PotPayout.Pot.crossMarginBuffer.op ::
          u64ToLeBytes (UInt64.ofNat d.payout) := rfl
      rw [request] at run
      obtain ⟨-, m, -, only, size, -, -⟩ := WithdrawArrives.corePays .crossMarginBuffer run
      have member : d.mkt.key ∈ [d.mkt.key, d.dest.key, d.vault.key] := .head _
      have new := (holds_ d.mkt.key member).2 size (by rw [m.2.1]; decide)
      have was := (holds_ d.mkt.key member).1
      rw [kMkt] at new was only
      refine ⟨is.1, ?_⟩
      rw [new.2.1, show (after.acctOrEmpty market).lamports = (c₀.acctOrEmpty market).lamports from
        congrArg (·.lamports) only, ← was.2.1]
      change _ = (d.c.acctOrEmpty d.mkt.key).lamports
      rw [kMkt]
    have record : IsRecord (d.committed.acctOrEmpty market) program Percolator.Rec.Market.size
        Percolator.Rec.Market.marker := by
      refine ⟨?_, is.1, is.2.1, is.2.2.1⟩
      rw [owner.2, mktOld]; decide
    have cash := arrives.2.1
    have rest := arrives.2.2.1
    rw [kMkt] at cash rest
    change _ + d.payout = d.cash at cash
    have c : d.cash = 1600000000 := by
      change cashIn .crossMarginBuffer (Percolator.Rec.Market.readBytes d.mkt.old.data) = _
      rw [mktOld]; decide +kernel
    rw [payout, c] at cash
    have same := Core.Proofs.Committed.shell d market
    have was : d.c.acctOrEmpty market = bankruptcyBacked.market.at_ market := old _ _ market_in rfl
    rw [was] at same
    have bytes : (d.committed.acctOrEmpty market).data = once.market.data := by
      refine market_is record ⟨by decide +kernel, by decide +kernel⟩ ?_
      change OnlyCashChanges .crossMarginBuffer d.mkt.before (Percolator.Core.Audit.marketAt d.committed market) at rest
      change Percolator.Core.Audit.marketAt d.committed market = _
      have before_ : d.mkt.before = Percolator.Rec.Market.readBytes bankruptcyBacked.market.data := by
        change Percolator.Rec.Market.readBytes d.mkt.old.data = _
        rw [mktOld]
        rfl
      rw [before_] at rest
      have now : (Percolator.Core.Audit.marketAt d.committed market).crossMarginBuffer = 1200000000 := by
        refine UInt64.toNat_inj.mp ?_
        have b : (1200000000 : UInt64).toNat = 1200000000 := by decide
        change (Percolator.Core.Audit.marketAt d.committed market).crossMarginBuffer.toNat + _ = _ at cash
        omega
      rw [rest.trans (congrArg (fun n => { Percolator.Rec.Market.readBytes bankruptcyBacked.market.data with
        crossMarginBuffer := n }) now)]
      change _ = Percolator.Rec.Market.readBytes once.market.data
      simp only [once, bankruptcyBacked, marketOf, marketWith, poolWords]
      rw [market_read, market_read]
      exact of_numbers (by decide +kernel)
    refine accounts_eq (show _ = market from same.1) (owner.1.trans ?_) (owner.2.trans ?_) bytes
      (show _ = false from same.2)
    · decide +kernel
    · rw [mktOld]; decide +kernel
  refine committed_changes d from_ ok
    [once.crossMarginBufferPool.at_ crossMarginBufferKey, once.crossMarginBufferReceipt.at_ crossMarginBufferShares,
        once.market.at_ market,
      (tokensOf saver once.poolHas).at_ poolTokens, once.vault.at_ vault] ?_ rfl ?_ ?_ ?_
  · have only := (WithdrawPromises.nothingElse d ok).1
    rw [kPool, kReceipt, kMkt, kDest, kVault] at only
    exact only
  · rw [listed]; decide +kernel
  · intro a member
    have all : ∀ w : World, ∀ (p r m v : Body) (n : UInt64),
        ∀ a ∈ allAccounts { w with crossMarginBufferPool := p, crossMarginBufferReceipt := r, market := m,
                                   vault := v, poolHas := n },
          a ∈ allAccounts w ∨ a ∈ [p.at_ crossMarginBufferKey, r.at_ crossMarginBufferShares, m.at_ market,
            (tokensOf saver n).at_ poolTokens, v.at_ vault] := by
      intro w p r m v n
      others
    exact all bankruptcyBacked _ _ _ _ _ a member
  · intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp [allAccounts], poolNow⟩
    · exact ⟨by simp [allAccounts], receiptNow⟩
    · exact ⟨market_in, marketNow⟩
    · exact ⟨poolTokens_in, tokensNow.1⟩
    · exact ⟨vault_in, tokensNow.2⟩

/-- 8 and 9: all premises hold together, on a chain that the BufferPools program and the real Core reached: two
withdrawals, one after the other, from a pool without a waiting time. -/
theorem shown8 : Pooled poolsDep dep (chain bankruptcyBacked) crossMarginBufferKey ∧
    (poolAt (chain bankruptcyBacked) crossMarginBufferKey).withdrawDelaySlots = 0 ∧
    ∃ (d₁ d₂ : Audit.Withdraw .crossMarginBuffer) (c' : Chain), d₁.c = chain bankruptcyBacked ∧
      Run crossMarginFunder crossMarginBufferKey d₁.c ([d₁] ++ d₂ :: []) c' := by
  obtain ⟨d₁, ok₁, dep₁, c₁, p₁, -, ix₁, m₁⟩ := first
  obtain ⟨d₂, ok₂, dep₂, c₂, p₂, -, -, m₂⟩ := second
  have key (d : Audit.Withdraw .crossMarginBuffer) (m : d.metas = metas) : d.pool.key = crossMarginBufferKey := by
    change d.key 0 = _
    unfold Attempt.key
    simp only [m]
    rfl
  have next : d₁.committed = d₂.c := (first_leaves d₁ ok₁ dep₁ c₁ ix₁ m₁).trans c₂.symm
  refine ⟨pooled_bankruptcyBacked .crossMarginBuffer, ?_, d₁, d₂, d₂.committed, c₁, ?_⟩
  · have there : (crossMarginBufferPoolOf 1600000000).at_ crossMarginBufferKey ∈ allAccounts bankruptcyBacked := by
      simp [allAccounts, bankruptcyBacked, bankruptcyBufferShared, crossMarginBacked, crossMarginBufferShared]
    change (Pool.readBytes ((chain bankruptcyBacked).acctOrEmpty crossMarginBufferKey).data).withdrawDelaySlots = 0
    rw [show (chain bankruptcyBacked).acctOrEmpty crossMarginBufferKey =
        (crossMarginBufferPoolOf 1600000000).at_ crossMarginBufferKey from
      holds there]
    decide +kernel
  · have two : Run crossMarginFunder crossMarginBufferKey d₂.c [d₂] d₂.committed :=
      .step d₂ p₂ (key d₂ m₂) ok₂ dep₂ (.done _)
    rw [← next] at two
    exact .step d₁ p₁ (key d₁ m₁) ok₁ dep₁ two

end Percolator.BufferPools.Proofs.ShareRunExample
