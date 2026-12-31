import Percolator.BufferPools.Audit.ShareValue
import Percolator.BufferPools.Proofs.History
import Percolator.BufferPools.Proofs.ShareRun
import Percolator.BufferPools.Proofs.WithdrawRealCore
import Percolator.Core.Proofs.EverybodyOut

/-!
# Everybody leaves a pool, and the last one is still paid

`ShareValue` 10. `Ready` is what a withdrawal needs of the chain. The start of the sentence has it (`ready_of`), one
withdrawal keeps it for the others (`one_leaves`), and there is such a call (`a_call`).
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.EverybodyOut
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator
open Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec
open Percolator.BufferPools.Audit Percolator.BufferPools.Audit.ShareValue
open Percolator.Core.Audit (marketAt tokens DexOf MarketOf)
open Percolator.Core.Audit.Payment (VaultReady)

/-! ### Words -/

/-- One who leaves: their receipt, the token account that they name, and the least that they accept. -/
structure Leaver where
  receipt : Pubkey
  into : Pubkey
  least : UInt64

def dexAt (c : Chain) (k : Pubkey) : Percolator.Rec.Dex := Percolator.Rec.Dex.readBytes (c.acctOrEmpty k).data
def mktAt (c : Chain) (pool : Pubkey) : Percolator.Rec.Market := marketAt c (poolAt c pool).market
def vaultOf (c : Chain) (pool : Pubkey) : Pubkey := (dexAt c (poolAt c pool).dex).vaultPda
def cashAt (kind : PoolKind) (c : Chain) (pool : Pubkey) : Nat := cashIn kind (mktAt c pool)
def sharesAt (c : Chain) (receipt : Pubkey) : Nat := (receiptAt c receipt).shares.toNat
/-- `payoutOf` for all shares of the receipt. -/
def owed (kind : PoolKind) (c : Chain) (pool receipt : Pubkey) : Nat :=
  payoutOf kind (poolAt c pool) (mktAt c pool) (receiptAt c receipt) (sharesAt c receipt)

/-- The ten accounts of the withdrawal of `l`. -/
def metasFor (c : Chain) (pool : Pubkey) (l : Leaver) : List TxAccMeta :=
  let p := poolAt c pool
  [⟨pool, true⟩, ⟨l.receipt, true⟩, ⟨(receiptAt c l.receipt).owner, false⟩, ⟨p.dex, false⟩, ⟨p.market, true⟩,
    ⟨l.into, true⟩, ⟨p.quoteMint, false⟩, ⟨vaultOf c pool, true⟩, ⟨poolTokenProg, false⟩, ⟨p.percolatorProg, false⟩]

/-- All shares of the receipt, for at least `least`. -/
def ixFor (kind : PoolKind) (c : Chain) (l : Leaver) : ByteArray :=
  ⟨(kind.withdrawOp :: (u64ToLeBytes (receiptAt c l.receipt).shares ++ u64ToLeBytes l.least)).toArray⟩

/-- `d` is the withdrawal of `l` at `c`, signed by the owner alone, with the real Core. -/
structure IsCall (poolsDep : Pubkey) {kind : PoolKind} (c : Chain) (pool : Pubkey) (l : Leaver) (d : Withdraw kind) :
    Prop where
  chain : d.c = c
  pid : d.pid = poolsDep
  signs : d.sg = [(receiptAt c l.receipt).owner]
  accounts : d.metas = metasFor c pool l
  data : d.ix = ixFor kind c l
  deployed : d.CoreIsDeployed
  answers : d.CoreAnswers

/-- The pool and what is behind it. -/
structure PotInOrder (kind : PoolKind) (poolsDep : Pubkey) (c : Chain) (pool : Pubkey) : Prop where
  isPool : IsPool c poolsDep pool
  ofKind : (poolAt c pool).poolKind = kind.byte
  signs : let p := poolAt c pool
    DslPdaExt.IsProgramAddress (u32ToLeBytes kind.tag ++ pubkeyToBytes p.market ++ u64ToLeBytes p.cooldownSlots ++
      u64ToLeBytes p.withdrawDelaySlots) p.bump poolsDep pool
  notZero : pool ≠ Pubkey.zero
  core : (poolAt c pool).percolatorProg ≠ poolsDep ∧ (poolAt c pool).percolatorProg ≠ splTokenProgId ∧
    (poolAt c pool).percolatorProg ≠ systemProgId
  notToken : poolsDep ≠ splTokenProgId
  market : let p := poolAt c pool
    IsRecord (c.acctOrEmpty p.market) p.percolatorProg Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
    (c.acctOrEmpty p.market).executable = false ∧ (mktAt c pool).dex = p.dex ∧
    (mktAt c pool).marketId = p.marketId ∧ (potOf kind).key (mktAt c pool) = pool
  dex : let p := poolAt c pool
    IsRecord (c.acctOrEmpty p.dex) p.percolatorProg Percolator.Rec.Dex.size Percolator.Rec.Dex.marker ∧
    (dexAt c p.dex).quoteMint = p.quoteMint
  vault : (c.acctOrEmpty (vaultOf c pool)).lamports ≠ 0 ∧ (c.acctOrEmpty (vaultOf c pool)).splDelegateOpt = 0

/-- What is asked for the leaver `l`. -/
structure Fit (kind : PoolKind) (poolsDep : Pubkey) (c : Chain) (pool : Pubkey) (l : Leaver) : Prop where
  record : IsReceipt c poolsDep l.receipt
  here : (receiptAt c l.receipt).pool = pool
  cooled : (poolAt c pool).cooldownSlots ≠ 0 →
    (receiptAt c l.receipt).lastDepositSlot.toNat + (poolAt c pool).cooldownSlots.toNat ≤ c.slot.toNat
  requested : (poolAt c pool).withdrawDelaySlots ≠ 0 →
    (receiptAt c l.receipt).pendingWithdrawShares = (receiptAt c l.receipt).shares ∧
    (receiptAt c l.receipt).withdrawUnlockSlot ≤ c.slot
  asks : 0 < l.least.toNat ∧ l.least.toNat ≤ owed kind c pool l.receipt
  apart : ((metasFor c pool l).map (·.key)).Nodup
  receives : let p := poolAt c pool
    VaultReady p.percolatorProg p.dex (dexAt c p.dex).vaultBump (dexAt c p.dex).decimals
      (c.acctOrEmpty (vaultOf c pool)) (c.acctOrEmpty p.quoteMint) (c.acctOrEmpty l.into) (vaultOf c pool) p.quoteMint
      (UInt64.ofNat (cashAt kind c pool)) ∧ (c.acctOrEmpty l.into).lamports ≠ 0
  sizes : ∀ m ∈ metasFor c pool l, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH

structure Ready (kind : PoolKind) (poolsDep : Pubkey) (c : Chain) (pool : Pubkey) (ls : List Leaver) : Prop where
  pot : PotInOrder kind poolsDep c pool
  once : (ls.map (·.receipt)).Nodup
  each : ∀ l ∈ ls, Fit kind poolsDep c pool l
  held : (ls.map fun l => sharesAt c l.receipt).sum ≤ (poolAt c pool).totalShares.toNat
  countable : Percolator.Core.Audit.PotPayout.Countable (mktAt c pool)
  /-- No gain needs the cross-margin buffer. -/
  free : kind = .crossMarginBuffer → (mktAt c pool).status = STATUS_RESOLVED ∨ (mktAt c pool).totalPosPnl = 0
  /-- The open positions ask nothing of the bankruptcy buffer. -/
  nothing : kind = .bankruptcyBuffer → Percolator.Core.Audit.Positions.bankruptcyBufferAsks (mktAt c pool) = 0 ∧
    Percolator.Core.Audit.Positions.openWorth (mktAt c pool) ≤ Percolator.Core.Audit.Positions.most

theorem tok {c : Chain} {k : Pubkey} (own : (c.acctOrEmpty k).owner = splTokenProgId) :
    tokens c k = (c.acctOrEmpty k).splAmount.toNat := by
  unfold Percolator.Core.Audit.tokens
  exact ite_eq_left (.inl own)

/-! ### One withdrawal -/

theorem word2 (op : UInt8) (a b : UInt64) :
    byteArrayReadU64 ⟨(op :: (u64ToLeBytes a ++ u64ToLeBytes b)).toArray⟩ 1 = a ∧
    byteArrayReadU64 ⟨(op :: (u64ToLeBytes a ++ u64ToLeBytes b)).toArray⟩ 9 = b := by
  constructor
  all_goals
    refine LeanSVM.Verify.MemBytes.byteArrayReadU64_of_word fun k hk => ?_
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl

variable {kind : PoolKind} {poolsDep : Pubkey} {c : Chain} {pool : Pubkey} {l : Leaver} {ls : List Leaver}

/-- All that `Allowed`, `WithdrawRealCore.Ready` and the answers need, of any withdrawal with these fields. -/
theorem facts {d : Withdraw kind} (ready : Ready kind poolsDep c pool (l :: ls)) (chain : d.c = c) (pid : d.pid =
    poolsDep)
    (sg : d.sg = [(receiptAt c l.receipt).owner]) (metas : d.metas = metasFor c pool l)
    (ix : d.ix = ixFor kind c l) :
    d.Allowed ∧ WithdrawRealCore.Ready d ∧ d.payout = owed kind c pool l.receipt ∧
    (∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0) ∧
    d.core.key ≠ splTokenProgId ∧ d.core.key ≠ systemProgId ∧
    (∀ k ∈ [d.mkt.key, d.dest.key, d.vault.key], (d.c.acctOrEmpty k).owner ≠ d.pid) := by
  have may := ready.each l List.mem_cons_self
  have pot := ready.pot
  have k0 : d.pool.key = pool := by change d.key 0 = _; unfold Attempt.key; simp only [metas]; rfl
  have k1 : d.receipt.key = l.receipt := by change d.key 1 = _; unfold Attempt.key; simp only [metas]; rfl
  have k2 : d.owner.key = (receiptAt c l.receipt).owner := by
    change d.key 2 = _; unfold Attempt.key; simp only [metas]; rfl
  have k3 : d.dex.key = (poolAt c pool).dex := by change d.key 3 = _; unfold Attempt.key; simp only [metas]; rfl
  have k4 : d.mkt.key = (poolAt c pool).market := by change d.key 4 = _; unfold Attempt.key; simp only [metas]; rfl
  have k5 : d.dest.key = l.into := by change d.key 5 = _; unfold Attempt.key; simp only [metas]; rfl
  have k6 : d.mint.key = (poolAt c pool).quoteMint := by
    change d.key 6 = _; unfold Attempt.key; simp only [metas]; rfl
  have k7 : d.vault.key = vaultOf c pool := by change d.key 7 = _; unfold Attempt.key; simp only [metas]; rfl
  have k8 : d.token.key = splTokenProgId := by change d.key 8 = _; unfold Attempt.key; simp only [metas]; rfl
  have k9 : d.core.key = (poolAt c pool).percolatorProg := by
    change d.key 9 = _; unfold Attempt.key; simp only [metas]; rfl
  have old0 : d.pool.old = c.acctOrEmpty pool := by change d.c.acctOrEmpty d.pool.key = _; rw [chain, k0]
  have old1 : d.receipt.old = c.acctOrEmpty l.receipt := by change d.c.acctOrEmpty d.receipt.key = _; rw [chain, k1]
  have old3 : d.dex.old = c.acctOrEmpty (poolAt c pool).dex := by
    change d.c.acctOrEmpty d.dex.key = _; rw [chain, k3]
  have old4 : d.mkt.old = c.acctOrEmpty (poolAt c pool).market := by
    change d.c.acctOrEmpty d.mkt.key = _; rw [chain, k4]
  have old5 : d.dest.old = c.acctOrEmpty l.into := by change d.c.acctOrEmpty d.dest.key = _; rw [chain, k5]
  have old6 : d.mint.old = c.acctOrEmpty (poolAt c pool).quoteMint := by
    change d.c.acctOrEmpty d.mint.key = _; rw [chain, k6]
  have old7 : d.vault.old = c.acctOrEmpty (vaultOf c pool) := by change d.c.acctOrEmpty d.vault.key = _; rw [chain, k7]
  have poolR : d.pool.before = poolAt c pool := by
    change Pool.readBytes d.pool.old.data = _; rw [old0]; rfl
  have recR : d.receipt.before = receiptAt c l.receipt := by
    change Receipt.readBytes d.receipt.old.data = _; rw [old1]; rfl
  have mktR : d.mkt.before = mktAt c pool := by
    change Percolator.Rec.Market.readBytes d.mkt.old.data = _; rw [old4]; rfl
  have shares : d.shares = sharesAt c l.receipt := by
    change (byteArrayReadU64 d.ix 1).toNat = _; rw [ix]; unfold ixFor; rw [(word2 ..).1]; rfl
  have least : d.least = l.least.toNat := by
    change (byteArrayReadU64 d.ix 9).toNat = _; rw [ix]; unfold ixFor; rw [(word2 ..).2]
  have cashEq : d.cash = cashAt kind c pool := by change cashIn kind d.mkt.before = _; rw [mktR]; rfl
  have payout : d.payout = owed kind c pool l.receipt := by
    unfold Withdraw.payout owed; rw [poolR, mktR, recR, shares]
  have held : sharesAt c l.receipt ≤ (poolAt c pool).totalShares.toNat := by
    have := ready.held
    simp only [List.map_cons, List.sum_cons] at this
    omega
  have asksPos : 0 < d.least := least ▸ may.asks.1
  have enough : d.least ≤ d.payout := by rw [least, payout]; exact may.asks.2
  have size : d.ix.size = 17 := by
    rw [ix]; unfold ixFor; simp [ByteArray.size, u64ToLeBytes]
  have count : d.metas.length = 10 := by rw [metas]; rfl
  have distinct : d.Distinct := by unfold Attempt.Distinct; rw [metas]; exact may.apart
  have writable : d.pool.writable ∧ d.receipt.writable ∧ d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable := by
    have w (k : Pubkey) (m : (⟨k, true⟩ : TxAccMeta) ∈ d.metas) : metaIsWritable d.metas k = true :=
      List.any_eq_true.mpr ⟨_, m, by simp⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change metaIsWritable d.metas d.pool.key = true
      rw [k0]; exact w _ (by rw [metas]; simp [metasFor])
    · change metaIsWritable d.metas d.receipt.key = true
      rw [k1]; exact w _ (by rw [metas]; simp [metasFor])
    · change metaIsWritable d.metas d.mkt.key = true
      rw [k4]; exact w _ (by rw [metas]; simp [metasFor])
    · change metaIsWritable d.metas d.dest.key = true
      rw [k5]; exact w _ (by rw [metas]; simp [metasFor])
    · change metaIsWritable d.metas d.vault.key = true
      rw [k7]; exact w _ (by rw [metas]; simp [metasFor])
  have formed : d.WellFormed := by
    refine ⟨count, by omega, distinct, ?_, old1 ▸ pid ▸ may.record, by rw [recR, k0]; exact may.here,
      by rw [recR, k2], old0 ▸ pid ▸ pot.isPool, by rw [poolR, k4], by rw [poolR, k3], by rw [poolR, k6],
      by rw [poolR, k9], by rw [k9, pid]; exact pot.core.1, by rw [poolR]; exact pot.ofKind, ?_, writable,
      by rw [k8]⟩
    · change d.owner.key ∈ d.sg
      rw [k2, sg]; exact List.mem_singleton_self _
    · unfold Withdraw.PoolCanSign
      rw [poolR, pid, k0]; exact pot.signs
  obtain ⟨⟨mktLive, mktOwner, mktSize, mktMark⟩, mktExec, mktDex, mktId, mktKey⟩ := pot.market
  have lives : d.MarketLives := by
    refine ⟨old4 ▸ mktLive, ?_⟩
    unfold IsMarketOf
    rw [old4, poolR, mktR]
    exact ⟨mktOwner, Nat.le_of_eq mktSize.symm, mktMark, mktId, mktDex⟩
  have due : d.Due := by
    have pos : 0 < d.shares := by
      apply Nat.pos_of_ne_zero
      intro zero
      have : d.payout = 0 := by
        rw [WithdrawPromises.payout_eq, zero]; simp
      omega
    have own : d.receipt.before.shares.toNat = d.shares := by rw [recR, shares]; rfl
    refine ⟨pos, Nat.le_of_eq own.symm, by rw [own, shares]; change _ ≤ d.pool.before.totalShares.toNat; rw [poolR]; exact held,
      ?_, ?_⟩
    · rw [poolR, recR, chain]; exact may.cooled
    · intro waits
      unfold Withdraw.waits at waits
      rw [poolR] at waits
      obtain ⟨all, time⟩ := may.requested waits
      refine ⟨?_, by rw [recR, chain]; exact time⟩
      change d.shares ≤ d.receipt.before.pendingWithdrawShares.toNat
      rw [recR, all, shares]; exact Nat.le_refl _
  have allowed : d.Allowed := ⟨formed, lives, due, asksPos, enough⟩
  obtain ⟨⟨vaultReady, intoLive⟩, dexRec⟩ := And.intro may.receives pot.dex
  obtain ⟨dexRec, dexMint⟩ := dexRec
  have most : d.payout ≤ cashAt kind c pool := cashEq ▸ WithdrawRealCore.payout_le d allowed
  have cashLt : cashAt kind c pool < 2 ^ 64 := by
    unfold cashAt cashIn; cases kind <;> exact UInt64.toNat_lt _
  have toNat (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have less : VaultReady (poolAt c pool).percolatorProg (poolAt c pool).dex (dexAt c (poolAt c pool).dex).vaultBump
      (dexAt c (poolAt c pool).dex).decimals (c.acctOrEmpty (vaultOf c pool)) (c.acctOrEmpty (poolAt c pool).quoteMint)
      (c.acctOrEmpty l.into) (vaultOf c pool) (poolAt c pool).quoteMint (UInt64.ofNat d.payout) := by
    obtain ⟨f, off, addr⟩ := vaultReady
    have eq : (UInt64.ofNat d.payout).toNat ≤ (UInt64.ofNat (cashAt kind c pool)).toNat := by
      rw [toNat _ cashLt, toNat _ (Nat.lt_of_le_of_lt most cashLt)]; exact most
    exact ⟨{ f with debit := Nat.le_trans eq f.debit
                    credit := Nat.lt_of_le_of_lt (Nat.add_le_add_left eq _) f.credit }, off, addr⟩
  have f := vaultReady.1
  have realReady : WithdrawRealCore.Ready d := by
    unfold WithdrawRealCore.Ready
    have dexB : Percolator.Rec.Dex.readBytes d.dex.old.data = dexAt c (poolAt c pool).dex := by rw [old3]; rfl
    refine ⟨old3 ▸ k9 ▸ dexRec, old4 ▸ k9 ▸ ⟨mktLive, mktOwner, mktSize, mktMark⟩, by rw [mktR, k3]; exact mktDex,
      by rw [mktR, k0]; exact mktKey, by rw [k0]; exact pot.notZero, by rw [k7, dexB]; rfl,
      by rw [k6, dexB]; exact dexMint.symm, old5 ▸ intoLive, old7 ▸ pot.vault.1, ?_, ?_, ?_, pid ▸ pot.notToken, ?_⟩
    · rw [mktR]
      have asked (isBankruptcyBuffer : potOf kind = .bankruptcyBuffer) := by
        have none_ := ready.nothing (by cases kind <;> first | rfl | exact nomatch isBankruptcyBuffer)
        exact And.intro (show Percolator.Core.Audit.Positions.bankruptcyBufferAsks (mktAt c pool) ≤
          (mktAt c pool).bankruptcyBuffer.toNat - (UInt64.ofNat d.payout).toNat from none_.1 ▸ Nat.zero_le _) none_.2
      refine ⟨fun open_ => ?_, fun _ => ready.countable, asked⟩
      have free := ready.free
      cases kind
      · rcases free rfl with resolved | none_
        · exact absurd resolved open_
        · rw [none_]
          exact Nat.le_trans (Nat.min_le_left ..) (Nat.zero_le _)
      · exact Nat.min_le_right ..
    · rw [dexB, k9, k3, old7, old6, old5, k7, k6]; exact less
    · intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · rw [old4]; exact mktExec
      · rw [old5]; exact f.dstNonExec
      · rw [old7]; exact f.srcNonExec
    · intro a member
      rw [chain]
      have inMetas : a.1 ∈ (metasFor c pool l).map (·.key) := by
        rw [← metas]
        simp only [Withdraw.asked, List.mem_cons, List.not_mem_nil, or_false] at member
        have m (i : Fin 10) : d.key i ∈ d.metas.map (·.key) := by
          unfold Attempt.key
          exact List.mem_map_of_mem (List.getElem_mem _)
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact m 3
        · exact m 4
        · exact m 0
        · exact m 5
        · exact m 6
        · exact m 7
        · exact m 8
      obtain ⟨meta_, inList, same⟩ := List.mem_map.mp inMetas
      rw [← same]; exact may.sizes _ inList
  refine ⟨allowed, realReady, payout, ?_, by rw [k9]; exact pot.core.2.1, by rw [k9]; exact pot.core.2.2, ?_⟩
  · intro k member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [chain, k7]; exact f.srcNative
    · rw [chain, k5]; exact f.dstNative
  · intro k member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rw [chain, pid]
    rcases member with rfl | rfl | rfl
    · rw [k4, mktOwner]; exact pot.core.1
    · rw [k5, f.dstOwner]; exact Ne.symm pot.notToken
    · rw [k7, f.srcOwner]; exact Ne.symm pot.notToken

/-- There is such a call, and it succeeds: the accounts and the data, and the real Core behind `cpi`. -/
theorem a_call (ready : Ready kind poolsDep c pool (l :: ls)) : ∃ d : Withdraw kind, IsCall poolsDep c pool l d ∧
    d.ok := by
  have may := ready.each l List.mem_cons_self
  have size : (ixFor kind c l).size = 17 := by unfold ixFor; simp [ByteArray.size, u64ToLeBytes]
  let d0 : Withdraw kind :=
    { c := c, pid := poolsDep, sg := [(receiptAt c l.receipt).owner], ix := ixFor kind c l, metas := metasFor c pool l
      cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none
      enough := Nat.le_refl 10
      fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by rw [size]; decide) may.sizes
      opcode := ⟨by omega, rfl⟩
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }
  obtain ⟨allowed, real, _, natives, notToken, notSystem, ownerless⟩ :=
    facts (d := d0) ready rfl rfl rfl rfl rfl
  obtain ⟨policy, deployed, accepts⟩ :=
    WithdrawRealCore.premises_together d0 allowed real natives notToken notSystem ownerless
  let d : Withdraw kind :=
    { d0 with
      cpi := WithdrawRealCore.answering d0 allowed real natives
      linked := [pubkeyToBytes d0.core.key]
      policy := policy
      unlinked := by
        constructor
        · intro m
          exact notToken (pubkeyToBytes_injective (List.mem_singleton.mp m)).symm
        · intro m
          exact notSystem (pubkeyToBytes_injective (List.mem_singleton.mp m)).symm }
  have request : d.request = d0.request := by
    have payout : d.payout = d0.payout := (WithdrawRealCore.same_rules d0 d.cpi d.linked policy d.unlinked).2.symm
    unfold Withdraw.request
    rw [payout]
    cases kind
    all_goals rfl
  have is : IsCall poolsDep c pool l d := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, deployed, fun c₁ ⟨clock, others, same⟩ _ _ => ?_⟩
    rw [request]
    exact accepts c₁ clock others same
  obtain ⟨may', real', -⟩ := facts ready is.chain is.pid is.signs is.accounts is.data
  exact ⟨d, is, WithdrawRealCore.succeeds d may' (WithdrawRealCore.would_of d may' real') is.answers⟩

theorem le_sum {a : Nat} {l : List Nat} (m : a ∈ l) : a ≤ l.sum := by
  induction m with
  | head => simp
  | tail b _ ih => simp only [List.sum_cons]; omega

theorem bytes_keep {a b : ChainAcct} (h : OnlyBalance a b) :
    b.owner = a.owner ∧ b.data.size = a.data.size ∧ b.splMint = a.splMint ∧ b.splOwner = a.splOwner ∧
    b.splState = a.splState ∧ b.splIsNative = a.splIsNative ∧ b.splDelegateOpt = a.splDelegateOpt ∧
    b.splDelegate = a.splDelegate := by
  obtain ⟨o, z, _, same⟩ := h
  have at_ (off i : Nat) (h : off + i < 64 ∨ 72 ≤ off + i) :
      byteArrayRead b.data (off + i) = byteArrayRead a.data (off + i) := same _ h
  refine ⟨o, z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact LeanSVM.Verify.DslSubWordAndSize.byteArrayReadPubkey_congr fun i h => at_ 0 i (by omega)
  · exact LeanSVM.Verify.DslSubWordAndSize.byteArrayReadPubkey_congr fun i h => at_ 32 i (by omega)
  · exact same 108 (by omega)
  · exact LeanSVM.Verify.DslSubWordAndSize.byteArrayReadU32_congr fun i h => at_ 109 i (by omega)
  · exact LeanSVM.Verify.DslSubWordAndSize.byteArrayReadU32_congr fun i h => at_ 72 i (by omega)
  · exact LeanSVM.Verify.DslSubWordAndSize.byteArrayReadPubkey_congr fun i h => at_ 76 i (by omega)

/-- Less cash of a pot keeps the market's sums countable. -/
theorem countable_less (kind : PoolKind) {a b : Percolator.Rec.Market} (only : OnlyCashChanges kind a b)
    (less : cashIn kind b ≤ cashIn kind a) (h : Percolator.Core.Audit.PotPayout.Countable a) :
    Percolator.Core.Audit.PotPayout.Countable b := by
  cases kind
  · unfold OnlyCashChanges at only
    unfold cashIn at less
    dsimp only at less
    have front : min (b.crossMarginBuffer.toNat + b.crossMarginLent.toNat) Percolator.Core.Audit.Positions.most *
          b.maxFrontBps.toNat /
          BPS_DEN.toNat ≤
        min (a.crossMarginBuffer.toNat + a.crossMarginLent.toNat) Percolator.Core.Audit.Positions.most *
          a.maxFrontBps.toNat /
          BPS_DEN.toNat := by
      rw [show b.crossMarginLent = a.crossMarginLent from (congrArg (·.crossMarginLent) only :),
        show b.maxFrontBps = a.maxFrontBps from (congrArg (·.maxFrontBps) only :)]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    refine ⟨Nat.le_trans ?_ h.1, Nat.le_trans front h.2⟩
    unfold Percolator.Core.Audit.Positions.funds
    rw [show b.realizedPool = a.realizedPool from (congrArg (·.realizedPool) only :)]
    have lent : b.crossMarginLent = a.crossMarginLent := (congrArg (·.crossMarginLent) only :)
    rw [lent] at front ⊢
    exact Nat.add_le_add_left (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) less,
      Nat.le_trans (Nat.min_le_right ..) (Nat.sub_le_sub_right front _)⟩) _
  · unfold OnlyCashChanges at only
    rw [only]
    exact h

/-- Less money in the bankruptcy buffer of a market whose positions ask nothing of it: they still ask nothing. -/
theorem asks_nothing_less {m n : Percolator.Rec.Market} (only_ : OnlyCashChanges .bankruptcyBuffer m n)
    (less : cashIn .bankruptcyBuffer n ≤ cashIn .bankruptcyBuffer m)
    (was : Percolator.Core.Audit.Positions.bankruptcyBufferAsks m = 0 ∧
      Percolator.Core.Audit.Positions.openWorth m ≤ Percolator.Core.Audit.Positions.most) :
    Percolator.Core.Audit.Positions.bankruptcyBufferAsks n = 0 ∧
      Percolator.Core.Audit.Positions.openWorth n ≤ Percolator.Core.Audit.Positions.most := by
  unfold OnlyCashChanges at only_
  change n.bankruptcyBuffer.toNat ≤ m.bankruptcyBuffer.toNat at less
  rw [only_]
  refine ⟨?_, was.2⟩
  have none_ := was.1
  unfold Percolator.Core.Audit.Positions.bankruptcyBufferAsks at none_ ⊢
  by_cases held : Percolator.Core.Audit.Positions.Uncleared m
  · rw [ite_eq_left held] at none_
    rw [ite_eq_left (show Percolator.Core.Audit.Positions.Uncleared { m with bankruptcyBuffer :=
        n.bankruptcyBuffer } from held)]
    change n.bankruptcyBuffer.toNat = 0
    omega
  · rw [ite_eq_right held] at none_
    rw [ite_eq_right (show ¬ Percolator.Core.Audit.Positions.Uncleared { m with bankruptcyBuffer :=
        n.bankruptcyBuffer } from held)]
    exact none_

/-- One withdrawal leaves all that the others need, and moves exactly what it pays. -/
theorem one_leaves {d : Withdraw kind} (ready : Ready kind poolsDep c pool (l :: ls)) (is : IsCall poolsDep c pool l d)
    (ok : d.ok) : Ready kind poolsDep d.committed pool ls ∧
    (∀ l' ∈ ls, owed kind c pool l'.receipt ≤ owed kind d.committed pool l'.receipt) ∧
    sharesAt d.committed l.receipt = 0 ∧ d.committed.slot = c.slot ∧
    (∀ r, IsReceipt c poolsDep r → r ≠ l.receipt → d.committed.acctOrEmpty r = c.acctOrEmpty r) ∧
    (∀ k, (c.acctOrEmpty k).owner = splTokenProgId → (d.committed.acctOrEmpty k).owner = splTokenProgId) ∧
    (∀ k, (c.acctOrEmpty k).owner = splTokenProgId → k ≠ vaultOf c pool →
      tokens c k + (if k = l.into then d.payout else 0) = tokens d.committed k) ∧
    tokens d.committed (vaultOf c pool) + d.payout = tokens c (vaultOf c pool) ∧
    cashAt kind d.committed pool + d.payout = cashAt kind c pool ∧
    vaultOf d.committed pool = vaultOf c pool ∧
    (poolAt d.committed pool).market = (poolAt c pool).market ∧
    (∀ k, d.after.acctOrEmpty k = d.committed.acctOrEmpty k) := by
  obtain ⟨may, _, paid, natives, _, _, _⟩ := facts ready is.chain is.pid is.signs is.accounts is.data
  have mayl := ready.each l List.mem_cons_self
  have pot := ready.pot
  have chain := is.chain
  have metas := is.accounts
  have k0 : d.pool.key = pool := by change d.key 0 = _; unfold Attempt.key; simp only [metas]; rfl
  have k1 : d.receipt.key = l.receipt := by change d.key 1 = _; unfold Attempt.key; simp only [metas]; rfl
  have k4 : d.mkt.key = (poolAt c pool).market := by change d.key 4 = _; unfold Attempt.key; simp only [metas]; rfl
  have k5 : d.dest.key = l.into := by change d.key 5 = _; unfold Attempt.key; simp only [metas]; rfl
  have k7 : d.vault.key = vaultOf c pool := by change d.key 7 = _; unfold Attempt.key; simp only [metas]; rfl
  have k9 : d.core.key = (poolAt c pool).percolatorProg := by
    change d.key 9 = _; unfold Attempt.key; simp only [metas]; rfl
  have poolR : d.pool.before = poolAt c pool := by
    change Pool.readBytes (d.c.acctOrEmpty d.pool.key).data = _; rw [chain, k0]; rfl
  have mktR : d.mkt.before = mktAt c pool := by
    change Percolator.Rec.Market.readBytes (d.c.acctOrEmpty d.mkt.key).data = _; rw [chain, k4]; rfl
  have quote : d.pool.before.quoteMint = (poolAt c pool).quoteMint := by rw [poolR]
  have slot : d.committed.slot = c.slot := by
    rw [← chain]
    unfold Attempt.committed
    split <;> rfl
  have fewer := WithdrawPromises.poolHasFewer d ok
  have arrives := WithdrawArrives.payoutArrives d ok is.deployed
  obtain ⟨moved, cashNow, onlyCash, _⟩ := arrives
  -- the pool
  have surv : d.pool.new = d.pool.committed := d.after_survivor ok fewer.2.2.2.1
  have poolNew : IsRecord (d.committed.acctOrEmpty pool) poolsDep Pool.size Pool.marker := by
    have r := fewer.2.2.2
    rw [surv, is.pid] at r
    rw [← k0]; exact r
  have total : ∃ t : UInt64, poolAt d.committed pool = { poolAt c pool with totalShares := t } ∧
      t.toNat + sharesAt c l.receipt = (poolAt c pool).totalShares.toNat := by
    refine ⟨d.pool.after.totalShares, ?_, ?_⟩
    · have : poolAt d.committed pool = d.pool.after := by
        rw [← k0]
        change Pool.readBytes d.pool.committed.data = Pool.readBytes d.pool.new.data
        rw [surv]
      rw [this, fewer.1, poolR]
    · have e := fewer.2.1
      have shares : d.shares = sharesAt c l.receipt := by
        change (byteArrayReadU64 d.ix 1).toNat = _; rw [is.data]; unfold ixFor; rw [(word2 ..).1]; rfl
      unfold Withdraw.total at e
      rw [poolR, shares] at e
      exact e
  obtain ⟨t, poolThen, total⟩ := total
  have fDex : (poolAt d.committed pool).dex = (poolAt c pool).dex := by rw [poolThen]
  have fMkt : (poolAt d.committed pool).market = (poolAt c pool).market := by rw [poolThen]
  have fMint : (poolAt d.committed pool).quoteMint = (poolAt c pool).quoteMint := by rw [poolThen]
  have fPerc : (poolAt d.committed pool).percolatorProg = (poolAt c pool).percolatorProg := by rw [poolThen]
  -- everything that is not one of the five
  have only : ∀ k, k ≠ pool → k ≠ l.receipt → k ≠ (poolAt c pool).market → k ≠ l.into → k ≠ vaultOf c pool →
      d.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k a b e f g
    have o := (WithdrawPromises.nothingElse d ok).1 k (by
      rw [k0, k1, k4, k5, k7]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨a, b, e, f, g⟩)
    rw [o, chain]
  -- the ten accounts of the one who left differ
  have apartL := mayl.apart
  simp only [metasFor, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at apartL
  obtain ⟨⟨_, _, p3, _, _, p6, p7, _, _⟩, ⟨_, r3, _, _, r6, r7, _, _⟩, _, ⟨d4, d5, d6, d7, _, _⟩,
    ⟨_, m6, m7, _, _⟩, ⟨i6, i7, _, _⟩, ⟨q7, _, _⟩, _⟩ := apartL
  have dexSame : d.committed.acctOrEmpty (poolAt c pool).dex = c.acctOrEmpty (poolAt c pool).dex :=
    only _ (Ne.symm p3) (Ne.symm r3) d4 d5 d7
  have mintSame : d.committed.acctOrEmpty (poolAt c pool).quoteMint = c.acctOrEmpty (poolAt c pool).quoteMint :=
    only _ (Ne.symm p6) (Ne.symm r6) (Ne.symm m6) (Ne.symm i6) q7
  have vaultThen : vaultOf d.committed pool = vaultOf c pool := by
    unfold vaultOf dexAt; rw [fDex, dexSame]
  -- the market
  obtain ⟨⟨mktLive, mktOwner, mktSize, mktMark⟩, mktExec, mktDex, mktId, mktKey⟩ := pot.market
  have stays := WithdrawArrives.marketStays d ok is.deployed
  have mktLamports : (d.committed.acctOrEmpty (poolAt c pool).market).lamports =
      (c.acctOrEmpty (poolAt c pool).market).lamports := by
    obtain ⟨c₀, after, run, holds⟩ := WithdrawArrives.coreRan d ok is.deployed
    have request : d.request = (potOf kind).op :: u64ToLeBytes (UInt64.ofNat d.payout) := by
      cases kind
      all_goals rfl
    rw [request] at run
    obtain ⟨-, market, -, onlyData, size, -, -⟩ := WithdrawArrives.corePays kind run
    have h := holds d.mkt.key (.head _)
    have new := h.2 size (by rw [market.2.1]; decide)
    have a : (d.committed.acctOrEmpty d.mkt.key).lamports = (after.acctOrEmpty d.mkt.key).lamports := new.2.1
    have b : (c₀.acctOrEmpty d.mkt.key).lamports = (d.c.acctOrEmpty d.mkt.key).lamports := h.1.2.1.symm
    rw [← k4, ← chain, a, congrArg (·.lamports) onlyData]
    exact b
  have mktExec' : (d.committed.acctOrEmpty (poolAt c pool).market).executable = false := by
    rw [(Percolator.Core.Proofs.Committed.shell d _).2, chain]; exact mktExec
  have mktAtThen : mktAt d.committed pool = marketAt d.committed d.mkt.key := by
    unfold mktAt; rw [fMkt, k4]
  have mktFields : (mktAt d.committed pool).dex = (mktAt c pool).dex ∧
      (mktAt d.committed pool).marketId = (mktAt c pool).marketId ∧
      (potOf kind).key (mktAt d.committed pool) = (potOf kind).key (mktAt c pool) := by
    rw [mktAtThen]
    rw [mktR] at onlyCash
    cases kind
    all_goals
      unfold OnlyCashChanges at onlyCash
      rw [onlyCash]
      exact ⟨rfl, rfl, rfl⟩
  have cashThen : cashAt kind d.committed pool + d.payout = cashAt kind c pool := by
    unfold cashAt
    rw [mktAtThen, cashNow]
    unfold Withdraw.cash; rw [mktR]
  -- the vault
  have vaultDelegate : (d.c.acctOrEmpty d.vault.key).splDelegateOpt = 0 := by rw [chain, k7]; exact pot.vault.2
  have vaultKeeps := bytes_keep (moved.sourceByOwner vaultDelegate)
  have vaultNative : (d.c.acctOrEmpty d.vault.key).splIsNative = 0 := natives _ List.mem_cons_self
  have vaultLamports : (d.committed.acctOrEmpty d.vault.key).lamports = (d.c.acctOrEmpty d.vault.key).lamports :=
    (moved.sourceByOwner vaultDelegate).2.2.1 vaultNative
  have intoKeeps := bytes_keep moved.destinationBytes
  have intoLamports : (d.committed.acctOrEmpty d.dest.key).lamports = (d.c.acctOrEmpty d.dest.key).lamports :=
    moved.unwrapped vaultNative
  have payLe : d.payout ≤ cashAt kind c pool := by
    have := cashThen; omega
  have cashLt : cashAt kind c pool < 2 ^ 64 := by
    unfold cashAt cashIn; cases kind <;> exact UInt64.toNat_lt _
  have toNat (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have payNat : (UInt64.ofNat d.payout).toNat = d.payout := toNat _ (Nat.lt_of_le_of_lt payLe cashLt)
  have left := moved.left
  have arrived := moved.arrived
  rw [payNat] at left arrived
  have rate := (WithdrawPromises.othersDoNotLose d ok).2
  have shares : d.shares = sharesAt c l.receipt := by
    change (byteArrayReadU64 d.ix 1).toNat = _; rw [is.data]; unfold ixFor; rw [(word2 ..).1]; rfl
  have dTotal : d.total = (poolAt c pool).totalShares.toNat := by unfold Withdraw.total; rw [poolR]
  have dCash : d.cash = cashAt kind c pool := by change cashIn kind d.mkt.before = _; rw [mktR]; rfl
  rw [dTotal, dCash, shares] at rate
  -- the others
  have other : ∀ l' ∈ ls, Fit kind poolsDep d.committed pool l' ∧
      sharesAt d.committed l'.receipt = sharesAt c l'.receipt ∧
      owed kind c pool l'.receipt ≤ owed kind d.committed pool l'.receipt := by
    intro l' member
    have m := ready.each l' (.tail _ member)
    have ap := m.apart
    simp only [metasFor, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at ap
    obtain ⟨⟨_, _, _, _, a5, _, _, _, _⟩, ⟨_, _, a4', a5', _, a7', _, _⟩, _, ⟨_, _, _, _, _, _⟩,
      ⟨b5, _, _, _, _⟩, ⟨b6, b7, _, _⟩, _, _⟩ := ap
    have notL : l'.receipt ≠ l.receipt := by
      intro h
      have n := ready.once
      simp only [List.map_cons, List.nodup_cons] at n
      exact n.1 (h ▸ List.mem_map_of_mem member)
    have ours := m.record
    have ownerIs : (c.acctOrEmpty l'.receipt).owner = poolsDep := ours.2.1
    have vaultF := mayl.receives.1.1
    have vaultF' := m.receives.1.1
    have recSame : d.committed.acctOrEmpty l'.receipt = c.acctOrEmpty l'.receipt := by
      refine only _ ?_ notL ?_ ?_ ?_
      · intro h
        have a := ours.2.2.2
        rw [h] at a
        exact absurd (a.symm.trans pot.isPool.2.2.2) (by decide)
      · intro h; rw [h, mktOwner] at ownerIs; exact pot.core.1 ownerIs
      · intro h; rw [h, vaultF.dstOwner] at ownerIs; exact pot.notToken ownerIs.symm
      · intro h; rw [h, vaultF.srcOwner] at ownerIs; exact pot.notToken ownerIs.symm
    have recAt : receiptAt d.committed l'.receipt = receiptAt c l'.receipt := by
      unfold receiptAt; rw [recSame]
    have sharesSame : sharesAt d.committed l'.receipt = sharesAt c l'.receipt := by
      unfold sharesAt; rw [recAt]
    have inSum : sharesAt c l'.receipt + sharesAt c l.receipt ≤ (poolAt c pool).totalShares.toNat := by
      have h := ready.held
      simp only [List.map_cons, List.sum_cons] at h
      have : sharesAt c l'.receipt ≤ (ls.map fun l => sharesAt c l.receipt).sum :=
        le_sum (List.mem_map.mpr ⟨l', member, rfl⟩)
      omega
    have more : owed kind c pool l'.receipt ≤ owed kind d.committed pool l'.receipt := by
      have pos : 0 < sharesAt c l'.receipt := by
        apply Nat.pos_of_ne_zero
        intro zero
        have a := m.asks
        have : owed kind c pool l'.receipt = 0 := by
          unfold owed payoutOf; rw [zero]; simp
        omega
      have part : sharesAt c l'.receipt * cashAt kind c pool / (poolAt c pool).totalShares.toNat ≤
          sharesAt c l'.receipt * cashAt kind d.committed pool / (poolAt d.committed pool).totalShares.toNat := by
        have tn : (poolAt d.committed pool).totalShares.toNat =
            (poolAt c pool).totalShares.toNat - sharesAt c l.receipt := by
          rw [poolThen]; change t.toNat = _; omega
        have cn : cashAt kind d.committed pool = cashAt kind c pool - d.payout := by omega
        rw [tn, cn]
        exact ShareRun.part_le rate (by omega) (by omega)
      have delay : (poolAt d.committed pool).withdrawDelaySlots = (poolAt c pool).withdrawDelaySlots := by
        rw [poolThen]
      unfold owed payoutOf
      rw [sharesSame, recAt, delay]
      dsimp only
      change _ ≤ (if _ then min (_ * cashAt kind d.committed pool / _) _ else _ * cashAt kind d.committed pool / _)
      change (if _ then min (_ * cashAt kind c pool / _) _ else _ * cashAt kind c pool / _) ≤ _
      split
      · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) part, Nat.min_le_right ..⟩
      · exact part
    have metasSame : metasFor d.committed pool l' = metasFor c pool l' := by
      unfold metasFor
      rw [vaultThen, recAt]
      simp only [fDex, fMkt, fMint, fPerc]
    have ownerInto : (c.acctOrEmpty l'.into).owner = splTokenProgId := vaultF'.dstOwner
    have into : (d.committed.acctOrEmpty l'.into = c.acctOrEmpty l'.into ∧ l'.into ≠ l.into) ∨ l'.into = l.into := by
      by_cases h : l'.into = l.into
      · exact .inr h
      refine .inl ⟨only _ ?_ ?_ ?_ h b7, h⟩
      · intro e
        have o := pot.isPool.2.1
        rw [← e, ownerInto] at o
        exact pot.notToken o.symm
      · intro e
        have o : (c.acctOrEmpty l.receipt).owner = poolsDep := mayl.record.2.1
        rw [← e, ownerInto] at o
        exact pot.notToken o.symm
      · intro e
        rw [e, mktOwner] at ownerInto
        exact pot.core.2.1 ownerInto
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, sharesSame, more⟩
    · unfold IsReceipt; rw [recSame]; exact m.record
    · rw [recAt]; exact m.here
    · rw [recAt, slot, poolThen]; exact m.cooled
    · rw [recAt, slot, poolThen]; exact m.requested
    · exact ⟨m.asks.1, Nat.le_trans m.asks.2 more⟩
    · rw [metasSame]; exact m.apart
    · have cn : cashAt kind d.committed pool + d.payout = cashAt kind c pool := cashThen
      have newLt : cashAt kind d.committed pool < 2 ^ 64 := by omega
      obtain ⟨⟨f, off, addr⟩, live⟩ := m.receives
      dsimp only
      rw [fDex, fMint, fPerc, vaultThen]
      unfold dexAt at *
      rw [dexSame, mintSame]
      have vNew : (d.committed.acctOrEmpty (vaultOf c pool)).splAmount.toNat + d.payout =
          (c.acctOrEmpty (vaultOf c pool)).splAmount.toNat := by rw [← k7, ← chain]; exact left
      have debitOld := f.debit
      rw [toNat _ cashLt] at debitOld
      have vk : d.committed.acctOrEmpty (vaultOf c pool) = d.committed.acctOrEmpty d.vault.key := by rw [k7]
      have vk0 : d.c.acctOrEmpty d.vault.key = c.acctOrEmpty (vaultOf c pool) := by rw [chain, k7]
      have dk0 : d.c.acctOrEmpty d.dest.key = c.acctOrEmpty l.into := by rw [chain, k5]
      obtain ⟨vo, vz, vm, vw, vs, vn, vdo, vd⟩ := vaultKeeps
      rw [vk0, ← vk] at vo vz vm vw vs vn vdo vd
      have vaultExec : (d.committed.acctOrEmpty (vaultOf c pool)).executable = false := by
        rw [(Percolator.Core.Proofs.Committed.shell d _).2, chain]; exact f.srcNonExec
      have intoExec : (d.committed.acctOrEmpty l'.into).executable = false := by
        rw [(Percolator.Core.Proofs.Committed.shell d _).2, chain]; exact f.dstNonExec
      have intoFacts : (d.committed.acctOrEmpty l'.into).owner = (c.acctOrEmpty l'.into).owner ∧
          (d.committed.acctOrEmpty l'.into).data.size = (c.acctOrEmpty l'.into).data.size ∧
          (d.committed.acctOrEmpty l'.into).splState = (c.acctOrEmpty l'.into).splState ∧
          (d.committed.acctOrEmpty l'.into).splMint = (c.acctOrEmpty l'.into).splMint ∧
          (d.committed.acctOrEmpty l'.into).splIsNative = (c.acctOrEmpty l'.into).splIsNative ∧
          (d.committed.acctOrEmpty l'.into).lamports = (c.acctOrEmpty l'.into).lamports ∧
          (d.committed.acctOrEmpty l'.into).splAmount.toNat + cashAt kind d.committed pool ≤
            (c.acctOrEmpty l'.into).splAmount.toNat + cashAt kind c pool := by
        rcases into with ⟨same, _⟩ | same
        · rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩
        · obtain ⟨o, z, mi, _, st, na, _, _⟩ := intoKeeps
          have dk : d.committed.acctOrEmpty d.dest.key = d.committed.acctOrEmpty l'.into := by rw [k5, same]
          have dk0' : d.c.acctOrEmpty d.dest.key = c.acctOrEmpty l'.into := by rw [dk0, same]
          rw [dk0', dk] at o z mi st na
          have lam := intoLamports
          rw [dk0', dk] at lam
          rw [dk0', dk] at arrived
          exact ⟨o, z, st, mi, na, lam, by omega⟩
      obtain ⟨io, iz, ist, imi, ina, ilam, ibal⟩ := intoFacts
      refine ⟨⟨?_, off, addr⟩, ilam ▸ live⟩
      have credit := f.credit
      rw [toNat _ cashLt] at credit
      refine
        { srcOwner := vo.trans f.srcOwner, mintOwner := f.mintOwner, dstOwner := io.trans f.dstOwner
          srcSize := vz.trans f.srcSize, mintSize := f.mintSize, dstSize := iz.trans f.dstSize
          mintInit := f.mintInit, mintDecimals := f.mintDecimals, srcInit := vs.trans f.srcInit
          dstInit := ist.trans f.dstInit, srcMint := vm.trans f.srcMint, dstMint := imi.trans f.dstMint
          srcNative := vn.trans f.srcNative, dstNative := ina.trans f.dstNative
          srcAuthority := vw.trans f.srcAuthority
          noMatchingDelegate := ?_, debit := ?_, credit := ?_
          srcNonExec := vaultExec, dstNonExec := intoExec }
      · have a := f.noMatchingDelegate
        rw [vdo, vd]; exact a
      · rw [toNat _ newLt]; omega
      · rw [toNat _ newLt]; omega
    · intro x member'
      rw [metasSame] at member'
      have old := m.sizes x member'
      by_cases h0 : x.key = pool
      · rw [h0]; rw [poolNew.2.2.1]; decide
      by_cases h1 : x.key = l.receipt
      · rw [h1]
        have r := (WithdrawPromises.receiptHasFewer d ok).2.2.1
        have s : d.receipt.new = d.receipt.committed := d.after_survivor ok r.1
        rw [s] at r
        have size := r.2.2.1
        change (d.committed.acctOrEmpty d.receipt.key).data.size = _ at size
        rw [← k1, size]; decide
      by_cases h4 : x.key = (poolAt c pool).market
      · rw [h4, ← k4, stays.2.1]; decide
      by_cases h5 : x.key = l.into
      · rw [h5, ← k5, intoKeeps.2.1, chain, k5]
        exact h5 ▸ old
      by_cases h7 : x.key = vaultOf c pool
      · rw [h7, ← k7, vaultKeeps.2.1, chain, k7]
        exact h7 ▸ old
      rw [only _ h0 h1 h4 h5 h7]; exact old
  have recGone : sharesAt d.committed l.receipt = 0 := by
    have has := WithdrawPromises.receiptHasFewer d ok
    have s : d.receipt.new = d.receipt.committed := d.after_survivor ok has.2.2.1.1
    have after : receiptAt d.committed l.receipt = d.receipt.after := by
      rw [← k1]
      change Receipt.readBytes d.receipt.committed.data = Receipt.readBytes d.receipt.new.data
      rw [s]
    have own : d.receipt.before.shares.toNat = d.shares := by
      have : d.receipt.before = receiptAt c l.receipt := by
        change Receipt.readBytes (d.c.acctOrEmpty d.receipt.key).data = _; rw [chain, k1]; rfl
      rw [this, shares]; rfl
    have e := has.1
    unfold sharesAt
    rw [after]
    omega
  have recsKept : ∀ r, IsReceipt c poolsDep r → r ≠ l.receipt → d.committed.acctOrEmpty r = c.acctOrEmpty r := by
    intro r rec ne
    have ownerIs : (c.acctOrEmpty r).owner = poolsDep := rec.2.1
    refine only _ ?_ ne ?_ ?_ ?_
    · intro h
      have a := rec.2.2.2
      rw [h] at a
      exact absurd (a.symm.trans pot.isPool.2.2.2) (by decide)
    · intro h; rw [h, mktOwner] at ownerIs; exact pot.core.1 ownerIs
    · intro h; rw [h, mayl.receives.1.1.dstOwner] at ownerIs; exact pot.notToken ownerIs.symm
    · intro h; rw [h, mayl.receives.1.1.srcOwner] at ownerIs; exact pot.notToken ownerIs.symm
  have tokenNot : ∀ k, (c.acctOrEmpty k).owner = splTokenProgId →
      k ≠ pool ∧ k ≠ l.receipt ∧ k ≠ (poolAt c pool).market := by
    intro k own
    refine ⟨?_, ?_, ?_⟩
    · intro h; have o := pot.isPool.2.1; rw [← h, own] at o; exact pot.notToken o.symm
    · intro h; have o : (c.acctOrEmpty l.receipt).owner = poolsDep := mayl.record.2.1
      rw [← h, own] at o; exact pot.notToken o.symm
    · intro h; rw [h, mktOwner] at own; exact pot.core.2.1 own
  have vk0 : d.c.acctOrEmpty d.vault.key = c.acctOrEmpty (vaultOf c pool) := by rw [chain, k7]
  have dk0 : d.c.acctOrEmpty d.dest.key = c.acctOrEmpty l.into := by rw [chain, k5]
  have intoNotVault : l.into ≠ vaultOf c pool := i7
  have tokenOwner : ∀ k, (c.acctOrEmpty k).owner = splTokenProgId →
      (d.committed.acctOrEmpty k).owner = splTokenProgId ∧
      (k ≠ vaultOf c pool → tokens c k + (if k = l.into then d.payout else 0) = tokens d.committed k) := by
    intro k own
    obtain ⟨n0, n1, n4⟩ := tokenNot k own
    by_cases hv : k = vaultOf c pool
    · refine ⟨?_, fun no => absurd hv no⟩
      have o := vaultKeeps.1
      rw [vk0, k7] at o
      rw [hv, o]
      exact mayl.receives.1.1.srcOwner
    by_cases hd : k = l.into
    · have o := intoKeeps.1
      rw [dk0, k5] at o
      refine ⟨by rw [hd, o]; exact mayl.receives.1.1.dstOwner, fun _ => ?_⟩
      have a := arrived
      rw [dk0, k5] at a
      rw [ite_eq_left hd, hd, tok mayl.receives.1.1.dstOwner, tok (o.trans mayl.receives.1.1.dstOwner)]
      exact a.symm
    have same := only k n0 n1 n4 hd hv
    refine ⟨by rw [same]; exact own, fun _ => ?_⟩
    rw [ite_eq_right hd]
    unfold Percolator.Core.Audit.tokens
    rw [same, Nat.add_zero]
  have vaultDrop : tokens d.committed (vaultOf c pool) + d.payout = tokens c (vaultOf c pool) := by
    have a := left
    rw [vk0, k7] at a
    have o := vaultKeeps.1
    rw [vk0, k7] at o
    rw [tok mayl.receives.1.1.srcOwner, tok (o.trans mayl.receives.1.1.srcOwner)]
    exact a
  have afterSame : ∀ k, d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
    intro k
    refine d.after_acct ok ?_
    by_cases h0 : k = pool
    · rw [h0]; exact .inl poolNew.1
    by_cases h1 : k = l.receipt
    · have has := (WithdrawPromises.receiptHasFewer d ok).2.2.1
      have s : d.receipt.new = d.receipt.committed := d.after_survivor ok has.1
      rw [s] at has
      rw [h1, ← k1]; exact .inl has.1
    by_cases h4 : k = (poolAt c pool).market
    · rw [h4, mktLamports]; exact .inl mktLive
    by_cases h5 : k = l.into
    · rw [h5, ← k5, intoLamports, chain, k5]; exact .inl mayl.receives.2
    by_cases h7 : k = vaultOf c pool
    · rw [h7, ← k7, vaultLamports, chain, k7]; exact .inl pot.vault.1
    rw [chain]; exact .inr (only k h0 h1 h4 h5 h7)
  refine ⟨⟨?_, ?_, fun l' h => (other l' h).1, ?_, ?_, ?_, ?_⟩, fun l' h => (other l' h).2.2, recGone, slot, recsKept,
    fun k own => (tokenOwner k own).1, fun k own no => (tokenOwner k own).2 no, vaultDrop, cashThen, vaultThen, fMkt,
    afterSame⟩
  · refine ⟨poolNew, ?_, ?_, pot.notZero, ?_, pot.notToken, ?_, ?_, ?_⟩
    · rw [poolThen]; exact pot.ofKind
    · dsimp only; rw [poolThen]; exact pot.signs
    · rw [fPerc]; exact pot.core
    · dsimp only
      rw [fMkt, fPerc, fDex]
      have mid : (poolAt d.committed pool).marketId = (poolAt c pool).marketId := by rw [poolThen]
      rw [mid]
      refine ⟨⟨mktLamports ▸ mktLive, ?_, ?_, ?_⟩, mktExec', mktFields.1.trans mktDex, mktFields.2.1.trans mktId,
        mktFields.2.2.trans mktKey⟩
      · rw [← k4, ← k9]; exact stays.1
      · rw [← k4]; exact stays.2.1
      · rw [← k4]; exact stays.2.2.1
    · dsimp only
      rw [fDex, fPerc, fMint]
      unfold dexAt
      rw [dexSame]
      exact pot.dex
    · rw [vaultThen, ← k7]
      refine ⟨?_, ?_⟩
      · rw [vaultLamports, chain, k7]; exact pot.vault.1
      · rw [vaultKeeps.2.2.2.2.2.2.1]; exact vaultDelegate
  · have n := ready.once
    simp only [List.map_cons, List.nodup_cons] at n
    exact n.2
  · have sums : (ls.map fun l => sharesAt d.committed l.receipt) = ls.map fun l => sharesAt c l.receipt :=
      List.map_congr_left fun l' h => (other l' h).2.1
    rw [sums, poolThen]
    have h := ready.held
    simp only [List.map_cons, List.sum_cons] at h
    change _ ≤ t.toNat
    omega
  · have only_ := onlyCash
    rw [mktR, ← mktAtThen] at only_
    exact countable_less kind only_ (by
      have := cashThen
      unfold cashAt at this
      omega) ready.countable
  · intro crossMarginBuffer
    have only_ := onlyCash
    rw [mktR, ← mktAtThen] at only_
    subst crossMarginBuffer
    unfold OnlyCashChanges at only_
    rw [only_]
    exact ready.free rfl
  · intro bankruptcyBuffer
    have only_ := onlyCash
    rw [mktR, ← mktAtThen] at only_
    subst bankruptcyBuffer
    exact asks_nothing_less only_ (by
      have := cashThen
      unfold cashAt at this
      omega) (ready.nothing rfl)

/-! ### What the induction needs besides -/

theorem sum_mono {α : Type} {f g : α → Nat} (ls : List α) (each : ∀ x ∈ ls, f x ≤ g x) :
    (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons a ls ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each a List.mem_cons_self) (ih fun x m => each x (.tail _ m))

/-- `Ready` reads only the accounts and the slot. -/
theorem ready_congr {kind : PoolKind} {poolsDep : Pubkey} {a b : Chain} {pool : Pubkey} {ls : List Leaver}
    (accts : a.acctOrEmpty = b.acctOrEmpty) (slot : a.slot = b.slot) (ready : Ready kind poolsDep b pool ls) :
    Ready kind poolsDep a pool ls := by
  have pools : poolAt a = poolAt b := by funext k; unfold poolAt; rw [accts]
  have receipts : receiptAt a = receiptAt b := by funext k; unfold receiptAt; rw [accts]
  have dexes : dexAt a = dexAt b := by funext k; unfold dexAt; rw [accts]
  have mkts : mktAt a = mktAt b := by funext k; unfold mktAt marketAt; rw [pools, accts]
  have vaults : vaultOf a = vaultOf b := by funext k; unfold vaultOf; rw [pools, dexes]
  have cashes : cashAt kind a = cashAt kind b := by funext k; unfold cashAt; rw [mkts]
  have shares_ : sharesAt a = sharesAt b := by funext k; unfold sharesAt; rw [receipts]
  have owes : owed kind a = owed kind b := by funext k r; unfold owed; rw [pools, mkts, receipts, shares_]
  have metas : metasFor a = metasFor b := by funext k l; unfold metasFor; rw [pools, receipts, vaults]
  obtain ⟨pot, once, each, held, countable, free, nothing⟩ := ready
  refine ⟨?_, once, fun l member => ?_, by rw [shares_, pools]; exact held, mkts ▸ countable,
    mkts ▸ free, mkts ▸ nothing⟩
  · obtain ⟨isPool, ofKind, signs, notZero, core, notToken, market, dex, vault⟩ := pot
    exact ⟨by unfold IsPool; rw [accts]; exact isPool, pools ▸ ofKind, pools ▸ signs, notZero, pools ▸ core,
      notToken, by rw [pools, mkts, accts]; exact market, by rw [pools, dexes, accts]; exact dex,
      by rw [vaults, accts]; exact vault⟩
  · obtain ⟨record, here, cooled, requested, asks, apart, receives, sizes⟩ := each l member
    exact ⟨by unfold IsReceipt; rw [accts]; exact record, receipts ▸ here,
      by rw [pools, receipts, slot]; exact cooled, by rw [pools, receipts, slot]; exact requested,
      owes ▸ asks, metas ▸ apart, by rw [pools, dexes, vaults, cashes, accts]; exact receives,
      by rw [metas, accts]; exact sizes⟩

/-- Of the pool only the number of shares changes. -/
theorem pool_after {kind : PoolKind} {poolsDep : Pubkey} {c : Chain} {pool : Pubkey} {l : Leaver} {ls : List Leaver}
    {d : Withdraw kind} (_ready : Ready kind poolsDep c pool (l :: ls)) (is : IsCall poolsDep c pool l d) (ok : d.ok) :
    ∃ t : UInt64, poolAt d.committed pool = { poolAt c pool with totalShares := t } := by
  have k0 : d.pool.key = pool := by change d.key 0 = _; unfold Attempt.key; simp only [is.accounts]; rfl
  have fewer := WithdrawPromises.poolHasFewer d ok
  have surv : d.pool.new = d.pool.committed := d.after_survivor ok fewer.2.2.2.1
  refine ⟨d.pool.after.totalShares, ?_⟩
  have now : poolAt d.committed pool = d.pool.after := by
    rw [← k0]
    change Pool.readBytes d.pool.committed.data = Pool.readBytes d.pool.new.data
    rw [surv]
  have before : d.pool.before = poolAt c pool := by
    change Pool.readBytes (d.c.acctOrEmpty d.pool.key).data = _; rw [is.chain, k0]; rfl
  rw [now, fewer.1, before]

end Percolator.BufferPools.Proofs.EverybodyOut
