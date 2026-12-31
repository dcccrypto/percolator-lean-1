import Percolator.BufferPools.Proofs.EverybodyOut

/-! # `ShareValue` 10: everybody can leave a pool one after the other, and the last one is still paid -/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.EverybodyOutPool
open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec
open Percolator.BufferPools.Audit Percolator.BufferPools.Audit.ShareValue
open Percolator.Core.Audit (marketAt tokens DexOf MarketOf dexAt)
open Percolator.BufferPools.Proofs.EverybodyOut (Leaver Ready PotInOrder Fit IsCall owed sharesAt cashAt mktAt vaultOf)
open Percolator.BufferPools.Proofs.History (Signs at_ look_pool of_pool Change Good)

/-- On a chain that this program reached, every pool can sign with its own address. -/
theorem pool_signs {dep : Deployment} {c : Chain} (reached : Reached dispatch dep c) :
    ∀ k P, at_ dep.progId c k = .pool P → Signs dep.progId k P := by
  have good := History.reached_good reached
  obtain ⟨program, notSystem, c₀, _, fresh, path⟩ := reached
  have none_ (k : Pubkey) : at_ dep.progId c₀ k = .none := History.look_foreign (fresh.unowned k)
  have start : Good dep.progId c₀ := by
    refine ⟨fun k there => absurd (none_ k) there, fun k R seen => ?_, fun k P seen => ?_⟩
    · cases (none_ k).symm.trans seen
    · cases (none_ k).symm.trans seen
  refine (History.carry program notSystem (fun c => ∀ k P, at_ dep.progId c k = .pool P → Signs dep.progId k P)
    (fun _ => True) ?_ ?_ path (fun _ _ => trivial) start ?_).2
  · intro a b _ _ _ _ _ _ change old k P seen
    cases change with
    | @newPool p Q _ _ now _ _ rest signs =>
      by_cases here : k = p
      · subst here
        cases now.symm.trans seen
        exact signs
      · exact old k P ((rest k here).look.symm.trans seen)
    | @receipt p r Q total pool now _ new _ _ _ _ rest =>
      by_cases here : k = p
      · subst here
        cases now.symm.trans seen
        exact old k Q pool
      by_cases isR : k = r
      · subst isR
        rcases new with none' | ⟨S, there, -⟩
        · cases none'.symm.trans seen
        · cases there.symm.trans seen
      exact old k P ((rest k here isR).look.symm.trans seen)
  · intro a b kept old k P seen
    exact old k P ((kept k).look.symm.trans seen)
  · intro k P seen
    cases (none_ k).symm.trans seen

/-- The leavers of the proofs: each asks for at least one unit. -/
def leaver (b : Pubkey × Pubkey) : Leaver := ⟨b.1, b.2, 1⟩

theorem due_eq {kind : PoolKind} {c : Chain} {pool r : Pubkey}
    (all : (poolAt c pool).withdrawDelaySlots ≠ 0 →
      (receiptAt c r).pendingWithdrawShares = (receiptAt c r).shares) (some_ : 0 < due kind c pool r) :
    owed kind c pool r = due kind c pool r := by
  unfold owed payoutOf due EverybodyOut.sharesAt EverybodyOut.mktAt held ShareValue.marketOf ShareValue.shares
  unfold due held ShareValue.marketOf ShareValue.shares at some_
  dsimp only at some_ ⊢
  by_cases waits : (poolAt c pool).withdrawDelaySlots = 0
  · rw [ite_eq_right (fun no => no waits), ite_eq_left waits]
  · rw [ite_eq_left waits, ite_eq_right waits, all waits]
    rw [ite_eq_right waits] at some_
    have pos : 0 < (receiptAt c r).shares.toNat := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero] at some_
      simp at some_
    rw [Nat.mul_div_cancel_left _ pos]

theorem ready_of (kind : PoolKind) (poolsDep core : Deployment) (c : Chain) (pool : Pubkey) (all : Leavers)
    (pooled : Pooled poolsDep core c pool) (paired : Paired core c pool) (isKind : (poolAt c pool).poolKind = kind.byte)
    (quote : (dexAt c (poolAt c pool).dex).quoteMint = (poolAt c pool).quoteMint)
    (plain : (c.acctOrEmpty (poolAt c pool).market).executable = false) (notToken : poolsDep.progId ≠ splTokenProgId)
    (only : OnlyItSigns core (Percolator.Core.Audit.Never.vaultOf c (poolAt c pool).dex))
    (order : Percolator.Core.Audit.Exit.TokenInOrder c (poolAt c pool).dex)
    (inOrder : InOrder c core.progId pool all) (may : ∀ b ∈ all, MayLeave kind c poolsDep.progId pool b.1)
    (free : kind = .crossMarginBuffer → (ShareValue.marketOf c pool).status = STATUS_RESOLVED ∨
      (ShareValue.marketOf c pool).totalPosPnl = 0)
    (nothing : kind = .bankruptcyBuffer → Percolator.Core.Audit.Positions.bankruptcyBufferAsks (ShareValue.marketOf c
        pool) = 0)
    (some_ : all ≠ []) : Ready kind poolsDep.progId c pool (all.map leaver) := by
  obtain ⟨reachedPools, reachedCore, notCore, isPool, perc, _, _⟩ := pooled
  obtain ⟨⟨mktOwner, mktSize, mktMark, mktDex⟩, mktId, key⟩ := paired
  have marketOf_ : MarketOf c core.progId (poolAt c pool).dex (poolAt c pool).market :=
    ⟨mktOwner, mktSize, mktMark, mktDex⟩
  have dexRecord := Percolator.Core.Proofs.Never.namedDexIsReal Percolator.Core.Proofs.Never.opsStep reachedCore
    (.inl marketOf_)
  have dexIs : DexOf c core.progId (poolAt c pool).dex := ⟨dexRecord.2.1, dexRecord.2.2.1, dexRecord.2.2.2⟩
  have payable := Percolator.Core.Proofs.EverybodyOut.payable reachedCore dexIs only order
  have vaultIs : vaultOf c pool = (dexAt c (poolAt c pool).dex).vaultPda := rfl
  have vaultName : Percolator.Core.Audit.Never.vaultOf c (poolAt c pool).dex = vaultOf c pool := rfl
  have lives (k : Pubkey) (is : k = (poolAt c pool).dex ∧ DexOf c core.progId k ∨
      MarketOf c core.progId (poolAt c pool).dex k ∨ Percolator.Core.Audit.PortfolioOf c core.progId
        (poolAt c pool).dex k) : (c.acctOrEmpty k).lamports ≠ 0 := by
    obtain ⟨_, _, _, sol⟩ := payable.sane
    exact sol k is
  obtain ⟨usableInit, usableMint, usableOwner, usableDelegate, _, usableNative⟩ := payable.usable
  rw [← vaultIs] at usableInit usableMint usableOwner usableDelegate usableNative
  have address := Percolator.Core.Proofs.EverybodyOut.address_ready payable.address
  rw [vaultName] at address
  have vaultLives : (c.acctOrEmpty (vaultOf c pool)).lamports ≠ 0 := vaultName ▸ payable.lives
  have covered : cashIn kind (mktAt c pool) ≤ tokens c (vaultOf c pool) := by
    have all_ := payable.backed [(poolAt c pool).market] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    refine Nat.le_trans ?_ (vaultName ▸ all_)
    unfold Percolator.Core.Audit.owedByAll Percolator.Core.Audit.owedBy
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [ite_eq_left marketOf_]
    unfold cashIn EverybodyOut.mktAt
    cases kind
    all_goals
      dsimp only
      omega
  have coreNot : core.progId ≠ splTokenProgId := by
    obtain ⟨b, member⟩ := List.exists_mem_of_ne_nil all some_
    have d := inOrder.differ b member
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at d
    obtain ⟨_, _, _, _, _, _, _, _, last, _⟩ := d
    exact Ne.symm last
  have pot : PotInOrder kind poolsDep.progId c pool := by
    have signs : Signs poolsDep.progId pool (poolAt c pool) :=
      pool_signs reachedPools pool _ (look_pool isPool.2)
    refine ⟨isPool, isKind, signs kind isKind, ?_, ?_, notToken, ?_, ?_, vaultLives, usableDelegate⟩
    · intro zero
      have off := (signs kind isKind).2
      rw [zero] at off
      exact absurd off (by decide +kernel)
    · rw [perc]
      exact ⟨Ne.symm notCore, coreNot, reachedCore.2.1⟩
    · dsimp only
      rw [perc]
      refine ⟨⟨lives _ (.inr (.inl marketOf_)), mktOwner, mktSize, mktMark⟩, plain, mktDex, mktId, ?_⟩
      rw [isKind] at key
      cases kind
      all_goals exact key
    · dsimp only
      rw [perc]
      exact ⟨⟨lives _ (.inl ⟨rfl, dexIs⟩), dexIs.1, dexIs.2.1, dexIs.2.2⟩, quote⟩
  have each : ∀ l ∈ all.map leaver, Fit kind poolsDep.progId c pool l := by
    intro l member
    obtain ⟨b, listed, rfl⟩ := List.mem_map.mp member
    have m := may b listed
    have owes := due_eq (kind := kind) (c := c) (pool := pool) (r := b.1) (fun w => (m.request w).1) m.worth
    obtain ⟨init, mint, native, live, exec, room⟩ := inOrder.receive b listed
    refine ⟨m.receipt.1, m.receipt.2, m.deposit, m.request, ?_, ?_, ?_, ?_⟩
    · exact ⟨show 0 < 1 by decide, show 1 ≤ owed kind c pool b.1 by rw [owes]; exact m.worth⟩
    · have d := inOrder.differ b listed
      change [pool, b.1, (receiptAt c b.1).owner, (poolAt c pool).dex, (poolAt c pool).market, b.2,
        (poolAt c pool).quoteMint, vaultOf c pool, splTokenProgId, (poolAt c pool).percolatorProg].Nodup
      rw [perc]
      exact d
    · have cashLt : cashAt kind c pool < 2 ^ 64 := by
        unfold EverybodyOut.cashAt cashIn
        cases kind
        all_goals exact UInt64.toNat_lt _
      have cashNat : (UInt64.ofNat (cashAt kind c pool)).toNat = cashAt kind c pool := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt cashLt]
      have vaultTok : tokens c (vaultOf c pool) = (c.acctOrEmpty (vaultOf c pool)).splAmount.toNat :=
        EverybodyOut.tok usableInit.1
      have intoTok : tokens c b.2 = (c.acctOrEmpty b.2).splAmount.toNat := EverybodyOut.tok init.1
      change tokens c b.2 + tokens c (vaultOf c pool) < 2 ^ 64 at room
      rw [vaultTok, intoTok] at room
      rw [vaultTok] at covered
      have mintFacts := order.mint
      dsimp only at mintFacts
      rw [quote] at mintFacts usableMint
      dsimp only
      refine ⟨⟨?_, address.1, ?_⟩, live⟩
      · refine
          { srcOwner := usableInit.1, mintOwner := mintFacts.1, dstOwner := init.1, srcSize := usableInit.2.1
            mintSize := mintFacts.2.1, dstSize := init.2.1, mintInit := mintFacts.2.2.1
            mintDecimals := mintFacts.2.2.2, srcInit := order.unfrozen, dstInit := init.2.2, srcMint := usableMint
            dstMint := mint, srcNative := usableNative, dstNative := native, srcAuthority := usableOwner
            noMatchingDelegate := .inl (by rw [usableDelegate]; decide), debit := ?_, credit := ?_
            srcNonExec := vaultName ▸ order.vault, dstNonExec := exec }
        · rw [cashNat]; exact covered
        · rw [cashNat]
          change (c.acctOrEmpty b.2).splAmount.toNat + cashAt kind c pool < 2 ^ 64
          change cashIn kind (mktAt c pool) ≤ _ at covered
          unfold EverybodyOut.cashAt
          omega
      · rw [perc]; exact address.2
    · intro x _
      exact order.sizes _
  have once : ((all.map leaver).map (·.receipt)).Nodup := by
    rw [List.map_map]; exact inOrder.once
  have countable : Percolator.Core.Audit.PotPayout.Countable (mktAt c pool) := by
    have all_ := payable.backed [(poolAt c pool).market] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    rw [vaultName] at all_
    unfold Percolator.Core.Audit.owedByAll Percolator.Core.Audit.owedBy at all_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at all_
    rw [ite_eq_left marketOf_] at all_
    obtain ⟨b, member⟩ := List.exists_mem_of_ne_nil all some_
    have room := (inOrder.receive b member).2.2.2.2.2
    have bps : (mktAt c pool).maxFrontBps.toNat ≤ BPS_DEN.toNat :=
      (payable.sane.2.2.1 _ marketOf_).1.2.2.2.2.2.2.2.2.2.2.2.1
    have held_ : (mktAt c pool).realizedPool.toNat + (mktAt c pool).crossMarginBuffer.toNat ≤
        Percolator.Core.Audit.Positions.most := by
      change tokens c b.2 + tokens c (vaultOf c pool) < 2 ^ 64 at room
      change (mktAt c pool).realizedPool.toNat + (mktAt c pool).crossMarginBuffer.toNat + _ + _ ≤ _ at all_
      unfold Percolator.Core.Audit.Positions.most
      omega
    refine ⟨?_, Nat.div_le_of_le_mul ?_⟩
    · unfold Percolator.Core.Audit.Positions.funds
      exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left ..) _) held_
    · rw [Nat.mul_comm BPS_DEN.toNat]
      exact Nat.mul_le_mul (Nat.min_le_right ..) bps
  have notional : Percolator.Core.Audit.Positions.openWorth (mktAt c pool) ≤
      Percolator.Core.Audit.Positions.most := by
    have limit : max (mktAt c pool).oiLong.toNat (mktAt c pool).oiShort.toNat * (mktAt c pool).markPrice.toNat ≤
        MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := (payable.sane.2.2.1 _ marketOf_).1.2.2.2.2.2.2.2.1
    have most_ : MAX_MKT_NOTIONAL.toNat + 1 ≤ Percolator.Core.Audit.Positions.most := by decide
    have pos : 0 < POS_SCALE.toNat := by decide
    unfold Percolator.Core.Audit.Positions.openWorth Percolator.Core.Audit.divUp
    split
    · exact Nat.zero_le _
    · refine Nat.le_trans (Nat.le_of_lt_succ ?_) most_
      rw [Nat.div_lt_iff_lt_mul pos, Nat.succ_mul, Nat.add_mul]
      omega
  refine ⟨pot, once, each, ?_, countable, free, fun bankruptcyBuffer => ⟨nothing bankruptcyBuffer, notional⟩⟩
  have cover := (History.sharesAreCovered poolsDep c pool ((all.map leaver).map (·.receipt)) reachedPools isPool once
    (fun k member => by
      obtain ⟨l, listed, rfl⟩ := List.mem_map.mp member
      exact ⟨(each l listed).record, (each l listed).here⟩)).1
  rw [List.map_map] at cover
  change ((all.map leaver).map fun l => sharesAt c l.receipt).sum + 1000 ≤ _ ∨
    _ ∧ ((all.map leaver).map fun l => sharesAt c l.receipt).sum = 0 at cover
  omega

/-- All of them, from `Ready`. -/
theorem all_leave {kind : PoolKind} {poolsDep pool : Pubkey} (ls : List Leaver) : ∀ (c : Chain),
    Ready kind poolsDep c pool ls → cashAt kind c pool < 2 ^ 64 → ∃ c',
    Leave kind poolsDep (poolAt c pool).percolatorProg pool c (ls.map fun l => (l.receipt, l.into)) c' ∧
    c'.slot = c.slot ∧ (∀ l ∈ ls, sharesAt c' l.receipt = 0) ∧
    (∀ r, IsReceipt c poolsDep r → r ∉ ls.map (·.receipt) → c'.acctOrEmpty r = c.acctOrEmpty r) ∧
    (∀ k, (c.acctOrEmpty k).owner = splTokenProgId → k ≠ vaultOf c pool →
      tokens c k + ((ls.filter fun l => decide (l.into = k)).map fun l => owed kind c pool l.receipt).sum ≤
        tokens c' k) ∧
    tokens c' (vaultOf c pool) + cashAt kind c pool = tokens c (vaultOf c pool) + cashAt kind c' pool ∧
    cashAt kind c' pool ≤ cashAt kind c pool := by
  induction ls with
  | nil =>
    intro c _ _
    exact ⟨c, .done c, rfl, fun _ no => absurd no List.not_mem_nil, fun _ _ _ => rfl,
      fun _ _ _ => by simp, rfl, Nat.le_refl _⟩
  | cons l ls ih =>
    intro c ready small
    obtain ⟨d, is, ok⟩ := EverybodyOut.a_call ready
    obtain ⟨next, more, gone, slot, records, owners, gets, drop, cash, vaultSame, marketSame, after⟩ :=
      EverybodyOut.one_leaves ready is ok
    have paid : d.payout = owed kind c pool l.receipt := by
      obtain ⟨_, _, pays, _⟩ := EverybodyOut.facts ready is.chain is.pid is.signs is.accounts is.data
      exact pays
    -- the chain after the call, which is the one after the instruction
    have accts : d.after.acctOrEmpty = d.committed.acctOrEmpty := funext after
    have slotAfter : d.after.slot = c.slot := by
      rw [d.after_eq ok]
      exact slot
    have ready' : Ready kind poolsDep d.after pool ls := EverybodyOut.ready_congr accts (slotAfter.trans slot.symm) next
    have cashAfter : cashAt kind d.after pool = cashAt kind d.committed pool := by
      unfold EverybodyOut.cashAt EverybodyOut.mktAt poolAt marketAt
      rw [accts]
    obtain ⟨c', leave, slot', zero, kept, tokensUp, vault, less⟩ := ih d.after ready' (by rw [cashAfter]; omega)
    have vaultAfter : vaultOf d.after pool = vaultOf c pool := by
      rw [← vaultSame]
      unfold EverybodyOut.vaultOf EverybodyOut.dexAt poolAt
      rw [accts]
    have coreAfter : (poolAt d.after pool).percolatorProg = (poolAt c pool).percolatorProg := by
      have : poolAt d.after pool = poolAt d.committed pool := by
        unfold poolAt
        rw [accts]
      rw [this]
      obtain ⟨t, is_⟩ := EverybodyOut.pool_after ready is ok
      rw [is_]
    have key : d.pool.key = pool ∧ d.receipt.key = l.receipt ∧ d.dest.key = l.into ∧
        d.core.key = (poolAt c pool).percolatorProg := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change d.key 0 = _; unfold Attempt.key; simp only [is.accounts]; rfl
      · change d.key 1 = _; unfold Attempt.key; simp only [is.accounts]; rfl
      · change d.key 5 = _; unfold Attempt.key; simp only [is.accounts]; rfl
      · change d.key 9 = _; unfold Attempt.key; simp only [is.accounts]; rfl
    have all_ : d.shares = held d.c l.receipt := by
      change (byteArrayReadU64 d.ix 1).toNat = _
      rw [is.data, is.chain]
      unfold EverybodyOut.ixFor
      rw [(EverybodyOut.word2 ..).1]
      rfl
    have noneAfter : sharesAt d.after l.receipt = 0 := by
      unfold EverybodyOut.sharesAt receiptAt at gone ⊢
      rw [accts]
      exact gone
    have once := ready.once
    rw [List.map_cons, List.nodup_cons] at once
    refine ⟨c', ?_, slot'.trans slotAfter, ?_, ?_, ?_, ?_, ?_⟩
    · have step : Leave kind poolsDep (poolAt c pool).percolatorProg pool d.c
          ((l.receipt, l.into) :: ls.map fun l => (l.receipt, l.into)) c' :=
        .step d is.pid ⟨key.2.2.2, is.deployed⟩ key.1 key.2.1 key.2.2.1 (by rw [is.chain]; exact is.signs) all_ ok
          (coreAfter ▸ leave)
      rw [is.chain] at step
      exact step
    · intro l' member
      rcases List.mem_cons.mp member with rfl | later
      · have isRec : IsReceipt d.after poolsDep l'.receipt := by
          have has := (WithdrawPromises.receiptHasFewer d ok).2.2.1
          have s : d.receipt.new = d.receipt.committed := d.after_survivor ok has.1
          rw [s, is.pid] at has
          unfold IsReceipt
          rw [accts, ← key.2.1]
          exact has
        have stays := kept l'.receipt isRec once.1
        unfold EverybodyOut.sharesAt receiptAt at noneAfter ⊢
        rw [stays]
        exact noneAfter
      · exact zero l' later
    · intro r rec out
      rw [List.map_cons, List.mem_cons, not_or] at out
      have now : d.after.acctOrEmpty r = c.acctOrEmpty r := by
        rw [accts]; exact records r rec out.1
      have rec' : IsReceipt d.after poolsDep r := by
        unfold IsReceipt
        rw [now]
        exact rec
      exact (kept r rec' out.2).trans now
    · intro k own notVault
      have ownAfter : (d.after.acctOrEmpty k).owner = splTokenProgId := by
        rw [accts]; exact owners k own
      have later := tokensUp k ownAfter (vaultAfter ▸ notVault)
      have tokensNow : tokens d.after k = tokens d.committed k := by
        unfold Percolator.Core.Audit.tokens
        rw [accts]
      have sum : ((ls.filter fun l => decide (l.into = k)).map fun l => owed kind c pool l.receipt).sum ≤
          ((ls.filter fun l => decide (l.into = k)).map fun l => owed kind d.after pool l.receipt).sum := by
        refine EverybodyOut.sum_mono _ fun x member => ?_
        have : owed kind d.after pool x.receipt = owed kind d.committed pool x.receipt := by
          unfold EverybodyOut.owed EverybodyOut.mktAt EverybodyOut.sharesAt poolAt receiptAt marketAt
          rw [accts]
        rw [this]
        exact more x (List.mem_filter.mp member).1
      have now := gets k own notVault
      by_cases here : l.into = k
      · rw [List.filter_cons_of_pos (by simpa using here), List.map_cons, List.sum_cons]
        rw [ite_eq_left here.symm] at now
        omega
      · rw [List.filter_cons_of_neg (by simpa using here)]
        rw [ite_eq_right (fun h => here h.symm)] at now
        omega
    · have vaultNow : tokens d.after (vaultOf c pool) = tokens d.committed (vaultOf c pool) := by
        unfold Percolator.Core.Audit.tokens
        rw [accts]
      rw [vaultAfter] at vault
      omega
    · omega

/-- **Everybody can leave a pool one after the other, and the last one is still paid.** -/
theorem everybodyLeavesThePool : EverybodyLeavesThePool := by
  intro kind poolsDep core c pool all pooled paired isKind dex quote plain notToken only order inOrder may free nothing
  by_cases empty : all = []
  · subst empty
    refine ⟨c, .done c, rfl, fun _ no => absurd no List.not_mem_nil, ?_⟩
    omega
  have ready := ready_of kind poolsDep core c pool all pooled paired isKind quote plain notToken only order inOrder
    may free nothing empty
  have perc : (poolAt c pool).percolatorProg = core.progId := pooled.2.2.2.2.1
  have small : cashAt kind c pool < 2 ^ 64 := by
    unfold EverybodyOut.cashAt cashIn
    cases kind
    all_goals exact UInt64.toNat_lt _
  obtain ⟨c', leave, slot, zero, _, tokensUp, vault, less⟩ := all_leave (all.map leaver) c ready small
  have pairs : ((all.map leaver).map fun l => (l.receipt, l.into)) = all := by
    rw [List.map_map]
    exact List.map_id _
  rw [pairs, perc] at leave
  refine ⟨c', leave, slot, fun b member => ?_, ?_⟩
  · have listed : leaver b ∈ all.map leaver := List.mem_map_of_mem member
    have none_ : held c' b.1 = 0 := zero (leaver b) listed
    refine ⟨none_, ?_⟩
    obtain ⟨init, _⟩ := inOrder.receive b member
    have notVault : b.2 ≠ vaultOf c pool := by
      have d := inOrder.differ b member
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at d
      obtain ⟨_, _, _, _, _, ⟨_, apart, _, _⟩, _⟩ := d
      exact apart
    have up := tokensUp b.2 init.1 notVault
    have sum : dueTo kind c pool all b.2 =
        (((all.map leaver).filter fun l => decide (l.into = b.2)).map fun l => owed kind c pool l.receipt).sum := by
      unfold dueTo
      rw [List.filter_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x inside => ?_)
      have m := may x (List.mem_filter.mp inside).1
      exact (due_eq (fun w => (m.request w).1) m.worth).symm
    rw [sum]
    exact up
  · change tokens c' (vaultOf c pool) + (cashAt kind c pool - cashAt kind c' pool) = tokens c (vaultOf c pool)
    omega

end Percolator.BufferPools.Proofs.EverybodyOutPool
