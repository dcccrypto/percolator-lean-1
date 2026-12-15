import Percolator.Verify.TypedShareLedgerInsDeposit

/-! Withdrawal queue accounting and the compiled insurance share ledger.

Before bootstrap dead = 0. The successful first deposit sets dead = nav + DEAD_INS_SHARES,
exactly 1000 at zero NAV. DeadPhase is only an admissibility condition. The transition
proofs fix that exact bootstrap contribution and keep it immutable on every later operation,
including withdrawals, queue operations, administrative operations, rollback and external steps.
-/

namespace Percolator.Verify.TypedShareLedgerInsWithdraw

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedShareLedgerInsDeposit
open Percolator.Verify.TypedModuleMathAndIns


private theorem pending_sum_zero {c : Chain} {keys : List Pubkey}
    (zero : ∀ k ∈ keys, insPendingOf c k = 0) : insPendingSum c keys = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro n member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
  exact zero k hk

/-- Exact queue accounting for the authenticated withdrawal target and decoded burn. -/
structure InsWithdrawPending (c post : Chain) (keys : List Pubkey) (pool target rec : Pubkey)
    (burn : Nat) : Prop where
  pending : insPendingOf post rec = if insDelayOf c target = 0 then insPendingOf c rec
    else insPendingOf c rec - burn
  others : ∀ k ∈ keys, k ≠ rec → insPendingOf post k = insPendingOf c k
  delayed : target = pool → 0 < insDelayOf c pool →
    insPendingSum post keys + burn = insPendingSum c keys
  instant : target = pool → insDelayOf c pool = 0 →
    insPendingSum post keys = 0 ∧ insPendingSum c keys = 0
  otherPool : target ≠ pool → insPendingSum post keys = insPendingSum c keys

private theorem pending_toNat_sub {delay pending burn : UInt64}
    (covered : delay ≠ 0 → burn.toNat ≤ pending.toNat) :
    (if delay > 0 then pending - burn else pending).toNat =
      if delay.toNat = 0 then pending.toNat else pending.toNat - burn.toNat := by
  by_cases zero : delay.toNat = 0
  · have eq : delay = 0 := UInt64.toNat_inj.mp zero
    rw [eq]
    rfl
  · have pos : delay > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero zero)
    rw [ite_eq_left pos, ite_eq_right zero]
    exact u64_sub_toNat_noWrap (covered (fun eq => zero (eq ▸ rfl)))

/-- Queue consumption changes only its four queue fields and preserves the exact pending subtraction. -/
theorem ins_commitExitQueue_effect {s t : SvmState} {receipt : Ptr} {delay burn cap : UInt64}
    (valid : SpanValid receipt InsRecOff.size)
    (run : commitExitQueue receipt delay burn cap s = .ok () t) :
    MemStackOr s t (inSpan (receipt + InsRecOff.pendingWithdrawShares) 40) ∧
      t.readU64 (receipt + InsRecOff.pendingWithdrawShares) =
        (if delay > 0 then s.readU64 (receipt + InsRecOff.pendingWithdrawShares) - burn
          else s.readU64 (receipt + InsRecOff.pendingWithdrawShares)) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold commitExitQueue at run
  svm_symexec +split run
  · refine ⟨by svm_pres_close, ?_, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    rw [ite_eq_left hc]
    svm_pres_close
  · refine ⟨by svm_pres_close, ?_, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    rw [ite_eq_left hc]
    svm_pres_close
  · refine ⟨by svm_pres_close, ?_, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    rw [ite_eq_right hc]
    svm_pres_close

private theorem commitExitQueue_step {β : Type} {receipt : Ptr} {delay burn cap : UInt64}
    {f : Unit → SolanaM β} {r : β} {s t : SvmState}
    (run : (commitExitQueue receipt delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (receipt + InsRecOff.pendingWithdrawShares) 40) s u ∧
      MathSpecs.StackStep s u 0 ∧ u.cpiHandler = s.cpiHandler ∧
      u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (SpanValid receipt InsRecOff.size →
        u.readU64 (receipt + InsRecOff.pendingWithdrawShares) =
          if delay > 0 then s.readU64 (receipt + InsRecOff.pendingWithdrawShares) - burn
          else s.readU64 (receipt + InsRecOff.pendingWithdrawShares)) ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, queue, tail⟩ := (bind_ok_iff ..).mp run
  have core : SymExec.SymFrame (SymExec.WSpan (receipt + InsRecOff.pendingWithdrawShares) 40) s u ∧
      u.stackSp = s.stackSp ∧ u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs := by
    unfold commitExitQueue at queue
    svm_symexec +split queue
    all_goals exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
  exact ⟨u, core.1, ⟨core.2.1 ▸ Nat.sub_le _ _, core.2.1 ▸ Nat.le_refl _⟩, core.2.2.1, core.2.2.2,
    fun valid => (ins_commitExitQueue_effect valid queue).2.1, tail⟩

private theorem writeU64_linked (s : SvmState) (p v : UInt64) :
    (s.writeU64 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl

/-- The withdrawal's effects before its optional CPI establish exact ledger field readbacks. -/
theorem ins_withdraw_writes_effect {a : InsLiquidityAccounts} {s t : SvmState}
    {burn cap : UInt64}
    (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (run : (do
      let current ← loadU64 a.receipt.dataPtr InsRecOff.shares
      let total ← loadU64 a.pool.dataPtr InsPoolOff.totalShares
      let delay ← loadU64 a.pool.dataPtr InsPoolOff.withdrawDelaySlots
      storeU64 a.receipt.dataPtr InsRecOff.shares (current - burn)
      let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
      storeU64 a.receipt.dataPtr InsRecOff.minShares
        (if current - burn == 0 then 0 else if oldMin ≤ current - burn then oldMin else current - burn)
      storeU64 a.pool.dataPtr InsPoolOff.totalShares (total - burn)
      commitExitQueue a.receipt.dataPtr delay burn cap
      pure ()) s = .ok () t) :
    MemStackOr s t (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) ∧
      t.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) =
        s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) - burn ∧
      t.readU64 (a.receipt.dataPtr + InsRecOff.shares) =
        s.readU64 (a.receipt.dataPtr + InsRecOff.shares) - burn ∧
      t.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
        (if s.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 then
          s.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) - burn
        else s.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares)) ∧
      t.readU32 (a.receipt.dataPtr + InsRecOff.magic) = s.readU32 (a.receipt.dataPtr + InsRecOff.magic) ∧
      readPubkey t (a.receipt.dataPtr + InsRecOff.pool) = readPubkey s (a.receipt.dataPtr + InsRecOff.pool) ∧
      t.readU32 (a.pool.dataPtr + InsPoolOff.magic) = s.readU32 (a.pool.dataPtr + InsPoolOff.magic) ∧
      t.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) =
        s.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  svm_symexec run using [commitExitQueue_step]
  have before : s₃.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
      s.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) := by svm_pres_close
  exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by rw [hcommitExitQueue_2 receiptSpan, before],
    by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by simpa only [hs₃, hs₂, hs₁, writeU64_cpiHandler] using hcommitExitQueue,
    by simpa only [hs₃, hs₂, hs₁, writeU64_linked] using hcommitExitQueue_1⟩

/-- Queue consumption frames the receipt's identity and its share balance. -/
theorem ins_commitExitQueue_receipt_frame {s t : SvmState} {receipt : Ptr} {delay burn cap : UInt64}
    (valid : SpanValid receipt InsRecOff.size)
    (run : commitExitQueue receipt delay burn cap s = .ok () t) :
    t.readU32 (receipt + InsRecOff.magic) = s.readU32 (receipt + InsRecOff.magic) ∧
      readPubkey t (receipt + InsRecOff.pool) = readPubkey s (receipt + InsRecOff.pool) ∧
      t.readU64 (receipt + InsRecOff.shares) = s.readU64 (receipt + InsRecOff.shares) := by
  unfold commitExitQueue at run
  svm_symexec +split run
  all_goals exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close⟩

/-- The compiled queue update has exactly the natural-number subtraction used by the ledger invariant. -/
theorem ins_commitExitQueue_pending {s t : SvmState} {receipt : Ptr} {delay burn cap : UInt64}
    (valid : SpanValid receipt InsRecOff.size)
    (covered : delay ≠ 0 → burn.toNat ≤ (s.readU64 (receipt + InsRecOff.pendingWithdrawShares)).toNat)
    (run : commitExitQueue receipt delay burn cap s = .ok () t) :
    (t.readU64 (receipt + InsRecOff.pendingWithdrawShares)).toNat =
      if delay.toNat = 0 then (s.readU64 (receipt + InsRecOff.pendingWithdrawShares)).toNat
      else (s.readU64 (receipt + InsRecOff.pendingWithdrawShares)).toNat - burn.toNat := by
  rw [(ins_commitExitQueue_effect valid run).2.1]
  exact pending_toNat_sub covered

/-- Burns covered by a live receipt leave the reserved dead shares completely untouched. -/
theorem ins_withdraw_exact_dead {progId pool rec : Pubkey} {c : Chain} {keys : List Pubkey}
    {dead burn : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (receipt : InsRecBound progId pool c rec) (covered : burn ≤ insSharesOf c rec) :
    insTotalShares c pool - burn = (insSharesSum c keys - burn) + dead ∧
      dead ≤ insTotalShares c pool - burn := by
  have member := inv.receipts.complete rec receipt
  have receiptBound : insSharesOf c rec ≤ insSharesSum c keys :=
    le_sumMap_of_mem member
  have equation := inv.totalShares_eq
  omega

private theorem not_rec_of_pool_size {progId bound : Pubkey} {c : Chain} {target : Pubkey}
    (sz : InsPoolOff.size.toNat ≤ (c.acctOrEmpty target).data.size) :
    ¬ InsRecBound progId bound c target := by
  rintro ⟨a, lk, _, hsz, _, _⟩
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup lk, hsz] at sz
  exact (by decide : ¬ InsPoolOff.size.toNat ≤ insReceiptLayout.size) sz

private theorem rec_bound_target_eq {progId b1 b2 : Pubkey} {c : Chain} {rec : Pubkey}
    (h1 : InsRecBound progId b1 c rec) (h2 : InsRecBound progId b2 c rec) : b1 = b2 := by
  obtain ⟨a, l1, _, _, _, k1⟩ := h1
  obtain ⟨b, l2, _, _, _, k2⟩ := h2
  cases Option.some.inj (l1.symm.trans l2)
  exact k1.symm.trans k2

/-- Withdrawal readbacks preserve any tracked pool, including a pool other than the withdrawal target. -/
theorem ins_withdraw_ledger_cases {progId pool target rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead burn : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (oldPoolSize : InsPoolOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (poolSize : InsPoolOff.size.toNat ≤ (c'.acctOrEmpty target).data.size)
    (live : target = pool → isLiveInsPool progId c' target)
    (receiptSize : (c.acctOrEmpty rec).data.size = InsRecOff.size.toNat)
    (oldReceipt : InsRecBound progId target c rec)
    (created : InsRecBound progId target c' rec)
    (identity : ∀ k, k ≠ target → k ≠ rec →
      (InsRecBound progId pool c' k ↔ InsRecBound progId pool c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (covered : burn ≤ insSharesOf c rec)
    (total : insTotalShares c' target = insTotalShares c target - burn)
    (changed : insSharesOf c' rec = insSharesOf c rec - burn)
    (pending : insPendingOf c' rec = if insDelayOf c target = 0 then insPendingOf c rec
      else insPendingOf c rec - burn)
    (queueCovered : insDelayOf c target ≠ 0 → burn ≤ insPendingOf c rec)
    (delay : insDelayOf c' target = insDelayOf c target) :
    InsShareLedgerInv progId pool keys dead c' ∧ InsWithdrawPending c c' keys pool target rec burn := by
  have oldNotRec {b : Pubkey} := not_rec_of_pool_size (progId := progId) (bound := b) oldPoolSize
  have dataSame {k : Pubkey} (nt : k ≠ target) (nr : k ≠ rec) (a : ChainAcct)
      (old : c.accts k = some a) (owner : a.owner = progId) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a', post, _, data⟩ := owned k a nt nr old owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact data
  have receiptData {k : Pubkey} (mem : k ∈ keys) (nr : k ≠ rec) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, old, owner, _⟩ := inv.receipts.sound k mem
    exact dataSame (fun eq => oldNotRec (eq ▸ inv.receipts.sound k mem)) nr a old owner
  have shares k (mem : k ∈ keys) (nr : k ≠ rec) : insSharesOf c' k = insSharesOf c k :=
    congrArg (fun d => (byteArrayReadU64 d InsRecOff.shares.toNat).toNat) (receiptData mem nr)
  have queues k (mem : k ∈ keys) (nr : k ≠ rec) : insPendingOf c' k = insPendingOf c k :=
    congrArg (fun d => (byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData mem nr)
  have receipts k (nr : k ≠ rec) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    by_cases eq : k = target
    · exact eq ▸ iff_of_false (not_rec_of_pool_size poolSize) oldNotRec
    · exact identity k eq nr
  refine ⟨?_, pending, queues, ?_, ?_, ?_⟩
  · by_cases tracked : target = pool
    · subst target
      exact ins_withdraw_ledger inv (live rfl) oldReceipt
        (fun k => if eq : k = rec then eq ▸ iff_of_true created oldReceipt else receipts k eq)
        covered total changed shares pending queues delay
    · have notRec : pool ≠ rec := by
        intro eq
        obtain ⟨a, old, _, size, _⟩ := inv.poolLive
        rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old] at receiptSize
        change a.data.size = 168 at size
        change a.data.size = 136 at receiptSize
        omega
      obtain ⟨a, old, owner, size, magic⟩ := inv.poolLive
      obtain ⟨a', post, ownerEq, dataEq⟩ := owned pool a (Ne.symm tracked) notRec old owner
      have poolData := dataSame (Ne.symm tracked) notRec a old owner
      have listedNotRec k (mem : k ∈ keys) : k ≠ rec := fun eq =>
        tracked (rec_bound_target_eq oldReceipt (inv.receipts.sound rec (eq ▸ mem)))
      exact ins_other_pool_ledger inv ⟨a', post, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
        (fun k => if eq : k = rec then eq ▸ iff_of_false
            (fun (r : InsRecBound progId pool c' rec) => tracked (rec_bound_target_eq created r))
            (fun (r : InsRecBound progId pool c rec) => tracked (rec_bound_target_eq oldReceipt r))
          else receipts k eq)
        (congrArg (fun d => (byteArrayReadU64 d InsPoolOff.totalShares.toNat).toNat) poolData)
        (fun k m => shares k m (listedNotRec k m))
        (fun k m => queues k m (listedNotRec k m))
        (congrArg (fun d => (byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData)
  · intro tracked positive
    have mem := inv.receipts.complete rec (tracked ▸ oldReceipt)
    have delta := insPendingSum_delta inv.receipts.nodup queues
    have nz : insDelayOf c target ≠ 0 := by
      rw [tracked]
      omega
    have bound := queueCovered nz
    simp only [ite_eq_left mem, ite_eq_right nz] at delta pending
    omega
  · intro tracked disabled
    have oldZero k (mem : k ∈ keys) : insPendingOf c k = 0 :=
      Classical.byContradiction fun nz => inv.pending_delay k mem nz disabled
    have newZero k (mem : k ∈ keys) : insPendingOf c' k = 0 :=
      if eq : k = rec then by rw [eq, pending, tracked, ite_eq_left disabled, oldZero rec (eq ▸ mem)]
      else (queues k mem eq).trans (oldZero k mem)
    exact ⟨pending_sum_zero newZero, pending_sum_zero oldZero⟩
  · intro diff
    exact sumMap_congr fun k m => queues k m fun eq =>
      diff (rec_bound_target_eq oldReceipt (eq ▸ inv.receipts.sound k m))

private theorem withdraw_dispatch_step {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {r : Unit} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (dispatched : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok r post) :
    InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  cases r
  exact ins_dispatch_withdraw_run parsed read dispatched

/-- A failed withdrawal handler rolls the complete compiled transaction back. -/
theorem ins_compiled_withdraw_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (failed : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi = c := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok _ _ =>
    have selected := withdraw_dispatch_step bounds nonempty opcode run
    rw [failed] at selected
    contradiction

/-- Rollback preserves receipt enumeration, exact supply slack, and every pending-share bound. -/
theorem ins_compiled_withdraw_revert_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (failed : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  rw [ins_compiled_withdraw_revert bounds nonempty opcode failed]
  exact inv


open CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

private theorem withdraw_cpi_external {progId : Pubkey} {h : VerifyCpiHandler}
    {mem proposed : UInt64 → UInt8} {call : CpiInvocation}
    (env : CpiAgaveStrict progId h) (run : h mem call = (0, proposed))
    (length : call.dataLen = 9) (opcode : mem call.dataPtr = 9 ∨ mem call.dataPtr = 25) :
    ¬ isSplTokenV1Inv mem call ∧ ¬ isSystemProgInv mem call := by
  constructor
  · intro ⟨w0, w1, w2, w3⟩
    have rejects : defaultCpiHandler mem call = (1, mem) := by
      cases hRes : resolveDefaultCpiInfos mem call with
      | none => simp [defaultCpiHandler, hRes]
      | some resolved =>
        rcases opcode with opcode | opcode
        all_goals simp [defaultCpiHandler, hRes, w0, w1, w2, w3, length, opcode,
          CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3]
    rw [env.policy.1 mem call (Or.inl ⟨w0, w1, w2, w3⟩), rejects] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  · intro system
    have rejects := ins_liquidity_system_rejects system length
      (opcode.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))
    rw [env.policy.1 mem call (Or.inr system), rejects] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1

private theorem peel_unit {β : Type} {a : SolanaM Unit} {f : Unit → SolanaM β}
    {s u t : SvmState} {r : β} (ha : a s = .ok () u) (h : (a >>= f) s = .ok r t) :
    f () u = .ok r t := by
  obtain ⟨⟨⟩, v, hv, hf⟩ := (bind_ok_iff ..).mp h
  rw [ha] at hv
  cases hv
  exact hf

private theorem withdraw_cpi_decode {s t : SvmState}
    {program dex market owner token mint vault tokenProgram : AccountView}
    {accs amount mk cd dl : UInt64} {bump op : UInt8} {tag : UInt64}
    (room : MathSpecs.StackRoom s 736) (nz : (736 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, market, owner, token, mint, vault, tokenProgram], inAccMem a 88)
    (mkMem : inAccMem mk 32) (cdMem : inAccMem cd 8) (dlMem : inAccMem dl 8)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = market ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = vault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiWithdrawInsurance program accs amount mk cd dl bump op tag s = .ok () t) :
    let buf := s.stackSp - 736
    let entries := withdrawEntries dex market owner token mint vault tokenProgram
    let views := [dex, market, owner, token, mint, vault, tokenProgram]
    let L := metasFirstLayout buf entries views (buf + 560 + 80) 1
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ CpiStaging.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = op ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 736 buf := CpiScratchBudget.of_room room nz
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, scX, cfgX, metasR, infosR, hdrR, bytesR, _⟩ :=
    marshal_stage (percProg := program) (op := op) (amount := amount) bg mems
  obtain ⟨u, hS⟩ := seeds_ok (buf + 560) mk cd dl bump tag sX
  have bn : buf.toNat + 736 = s.stackSp.toNat := by
    have h := bg.bNat
    change buf.toNat = s.stackSp.toNat - 736 at h
    have := room.1
    omega
  have hB : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  obtain ⟨scT, cfgS, fr, _⟩ := poolSeedGroup (bg.off_ne_zero (k := 560) (by decide)) hB mkMem cdMem
    ⟨by have := dlMem.1
        omega, dlMem.2⟩ hS
  have scratch : CpiScratchFrame buf s.stackSp s u := scT (by svm_frame_arith) (by svm_frame_arith) scX
  have disj (k : Ptr) (n : Nat) (hk : k.toNat + n ≤ 560) {x : Ptr}
      (hx : inSpanNat (buf + k) n x) : ¬ inSpanNat (buf + 560) 176 x := by
    unfold inSpanNat at hx ⊢
    have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have := room.2
    have hbk : (buf + k).toNat = buf.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hb5 : (buf + 560).toNat = buf.toNat + 560 := by svm_frame_arith
    omega
  have hlen : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have wire : CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scratch
      (metasR.preserve (W := inSpanNat (buf + 560) 176) fr (fun _ hx => disj 40 (16 * 7) (by decide) hx))
      (infosR.preserve (W := inSpanNat (buf + 560) 176) fr (fun _ hx => disj 152 (56 * 7) (by decide) hx))
      (hdrR.preserve (W := inSpanNat (buf + 560) 176) fr (fun _ hx =>
        disj 0 40 (by decide) (by simpa only [L, metasFirstLayout, u64_add_0] using hx)))
  have bytes := bytesR.preserve (W := inSpanNat (buf + 560) 176) fr
    (fun _ hx => disj 544 9 (by decide) (by rwa [hlen] at hx))
  unfold cpiWithdrawInsurance at run
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  rw [show stackAlloc 736 s = .ok buf { s with stackSp := buf } from rfl] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag
      let rc ← sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 80) 1
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, withdrawEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using run
  change writeMetasList L.metasPtr L.entries s2 = .ok () sM at hM
  change writeInfosList L.infosPtr L.views sM = .ok () sI at hI
  change CPI.writeInstruction buf program.keyPtr L.metasPtr
    (UInt64.ofNat L.entries.length) (buf + 544) 9 sI = .ok () sX at hX
  have grouped := peel_unit hOp grouped
  have grouped := peel_unit hM grouped
  have grouped := peel_unit hI grouped
  have grouped := peel_unit hX grouped
  have checked := peel_unit hS grouped
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = op :: _ at payload
  have low : buf.toNat ≤ s.stackSp.toNat := by
    have := bg.bNat
    omega
  exact ⟨u, wire, signed, scratch, cfgS.trans cfgX, (List.cons.inj payload).1,
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩⟩

private def WithdrawSuffix (a : InsLiquidityAccounts) (kind : UInt8) (payout : UInt64) : SolanaM Unit := do
  if payout > 0 then
    SolanaM.require (← AccountView.isWritable a.dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.market) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.token) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.vault) Err.invalidAccountData
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr a.tokenProgram PErr.invalidTokenProg
    let accs ← stackAlloc 56
    storeU64 accs 0 a.dex
    storeU64 accs 8 a.market
    storeU64 accs 16 a.pool
    storeU64 accs 24 a.token
    storeU64 accs 32 a.mint
    storeU64 accs 40 a.vault
    storeU64 accs 48 a.tokenProgram
    let bump ← loadU8 a.pool.dataPtr InsPoolOff.bump
    cpiWithdrawInsurance a.core accs payout a.market.keyPtr (a.pool.dataPtr + InsPoolOff.cooldownSlots)
      (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) bump (poolWithdrawOp kind) (poolTag kind)

private theorem withdraw_suffix_effect {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    {a : InsLiquidityAccounts} {s t : SvmState} {kind : UInt8} {payout : UInt64}
    (nd : ∀ i, b.nonDup i = true)
    (epool : a.pool = b.slotPtr 0) (_erec : a.receipt = b.slotPtr 1)
    (edex : a.dex = b.slotPtr 3) (emarket : a.market = b.slotPtr 4)
    (etoken : a.token = b.slotPtr 5) (emint : a.mint = b.slotPtr 6)
    (evault : a.vault = b.slotPtr 7) (etokProg : a.tokenProgram = b.slotPtr 8)
    (ecore : a.core = b.slotPtr 9)
    (room : MathSpecs.StackRoom s 849) (env : CpiAgaveStrict progId s.cpiHandler)
    (unlinked : s.linkedCalleeProgs = [])
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s)
      (fun k => k = b.key 0 ∨ k = b.key 1))
    (outside : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1]))
    (wp : TxCommitFrame.WritableSlot b 0) (wr : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    (run : WithdrawSuffix a kind payout s = .ok () t) :
    DepositReadback b s t ∧ TxCommitFrame.SlotReadback b t 0 ∧ TxCommitFrame.SlotReadback b t 1 ∧
      AccMemUnchanged s t (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size) ∧
      (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
        (InsRecBound progId pool (commitTx c metas signers t) k ↔ InsRecBound progId pool c k)) ∧
      (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
        ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  unfold WithdrawSuffix at run
  split at run
  · svm_symexec run using [@LeanSVM.Token2022.checkTokenOr2022ProgWithErr]
    have writtenRoom : MathSpecs.StackRoom s₈ 737 :=
      ⟨by have := room.1
          have := hstack.1
          omega, Nat.le_trans hstack.2 room.2⟩
    have tableFrame : MemStackOr s s₈ (fun _ => False) := by svm_pres_close
    have tableClean {p len : Ptr} (span : SpanValid p len) : AccMemUnchanged s s₈ p len :=
      tableFrame.accMemUnchanged span (fun _ _ hit => hit)
    have header8 (i : Fin 10) (canon : b.nonDup i = true) :
        AccMemUnchanged b.sPre s₈ (b.slotPtr i.val) 88 :=
      (headers i canon).trans (tableClean ⟨Nat.le_trans (by decide) (b.slot_info canon).1, by
        have := (b.slot_info canon).2.1
        change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
        omega⟩)
    have mapped : ∀ v ∈ [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram],
        ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
      intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, nd 3, edex⟩
      · exact ⟨4, nd 4, emarket⟩
      · exact ⟨0, nd 0, epool⟩
      · exact ⟨5, nd 5, etoken⟩
      · exact ⟨6, nd 6, emint⟩
      · exact ⟨7, nd 7, evault⟩
      · exact ⟨8, nd 8, etokProg⟩
    have mems v (member : v ∈ [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram]) :
        inAccMem v 88 := by
      obtain ⟨i, canon, rfl⟩ := mapped v member
      exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
    have poolMem : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid
      (FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
        (Nat.le_trans poolSize (Nat.le_add_right _ _))) (nd 0)
    have recMem : SpanValid (b.dataPtr 1) InsRecOff.size := FrameAuto.slot_spanValid
      (FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
        (Nat.le_trans recSize (Nat.le_add_right _ _))) (nd 1)
    have table : s₈.readU64 (accs + 0) = a.dex ∧ s₈.readU64 (accs + 8) = a.market ∧
        s₈.readU64 (accs + 16) = a.pool ∧ s₈.readU64 (accs + 24) = a.token ∧
        s₈.readU64 (accs + 32) = a.mint ∧ s₈.readU64 (accs + 40) = a.vault ∧
        s₈.readU64 (accs + 48) = a.tokenProgram :=
      ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
        by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
    obtain ⟨u, wire, signed, _, cfg, op, frame⟩ := withdraw_cpi_decode
      (writtenRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr (by
        have := writtenRoom.1
        change 736 < s₈.stackSp.toNat
        omega)) mems (inAccMem_sub (off := ABI.accKeyOffset) (mems a.market (by simp)) (by decide))
      (inAccMem_sub (epoolData ▸ poolMem)
        (by decide : InsPoolOff.cooldownSlots.toNat + 8 ≤ InsPoolOff.size.toNat))
      (inAccMem_sub (epoolData ▸ poolMem)
        (by decide : InsPoolOff.withdrawDelaySlots.toNat + 8 ≤ InsPoolOff.size.toNat))
      table run
    let L := metasFirstLayout (s₈.stackSp - 736)
      (withdrawEntries a.dex a.market a.pool a.token a.mint a.vault a.tokenProgram)
      [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram]
      (s₈.stackSp - 736 + 560 + 80) 1
    have linked : s₈.linkedCalleeProgs = [] := by
      rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      exact unlinked
    have handler : s₈.cpiHandler = s.cpiHandler := by svm_pres_close
    have opcode : u.mem (L.call.inv u).dataPtr = 9 ∨ u.mem (L.call.inv u).dataPtr = 25 := by
      rw [op]
      unfold poolWithdrawOp
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have direct : cpiModeOf u (L.call.inv u) = .direct := by
      simp only [cpiModeOf, cfg.2.2, linked, List.contains_nil, Bool.false_eq_true, ite_false]
    have programWindow : AccWindow a.core := ecore ▸ AccWindow.of_inAccMem
      ((WireAuto.CpiBufAuto.inAccMem_slot (nd 9)).mono (by
        change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
        omega))
    have envU : CpiAgaveStrict progId u.cpiHandler := wire.handler ▸ handler ▸ env
    obtain ⟨rb8, facts⟩ := ins_liquidity_post_cpi_readback b
      (ins_cpi_commit_frame_shared (pool := pool) b wire frame writtenRoom.2 header8 mapped
        programWindow direct envU signed (fun j _ nd header member writable owned
          ownerPtr lamportsPtr dataPtr dataLen foreign => by
          have external := withdraw_cpi_external envU signed.success wire.dataLen opcode
          apply ins_external_cpi_commit_not_receipt
          intro _ lookup assigned
          exact ins_external_cpi_commit_zero b j nd header envU signed.run external.1 external.2
            member writable owned ownerPtr lamportsPtr dataPtr dataLen foreign lookup assigned))
      wp wr poolOwner recOwner poolSize recSize
    obtain ⟨p, pf⟩ := facts.1 0 wp poolOwner
    have slotClean (j : Fin 10) :
        AccMemUnchanged s s₈ (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) :=
      tableClean (b.slot_spanValid (nd j)).1
    have totalFrame : MemStackOr b.sPre t
        (fun x => b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots (List.range 10) x) :=
      outside.trans (tableFrame.stack_then (wire.frameSlots signed b writtenRoom.2 (by
        intro v member _ _
        obtain ⟨i, canon, eq⟩ := mapped v member
        exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, by
          rw [eq]
          exact (b.slot_hdr_info_of_unchanged canon (header8 i canon)).2.2.1⟩)))
    have outsideCommit : AgaveAuto.AccountFrame c (commitTx c metas signers t)
        (fun k => ∃ i : Fin 10, k = b.key i) :=
      AgaveAuto.accountFrame_of_avoid b.hB (pid := progId) rfl totalFrame
        (AgaveAuto.SlotsAvoid.union
          (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i _ => ⟨i, rfl⟩))
          (AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)))
    have others := deposit_other_accounts b nd headers before outsideCommit (fun j writable => by
      rcases deposit_slot_effects b j wire signed frame writtenRoom.2 writable header8 mapped
        programWindow direct facts with ⟨read, bytes⟩ | foreign
      · exact Or.inl ⟨read, (slotClean j).trans bytes⟩
      · exact Or.inr foreign)
    have pClean := tableClean poolMem
    have rClean := tableClean recMem
    refine ⟨⟨rb8.1.trans (congrArg UInt64.toNat (pClean.readU64 poolMem (by decide)).symm),
      rb8.2.1.trans (congrArg UInt64.toNat (rClean.readU64 recMem (by decide)).symm),
      rb8.2.2.1.trans (congrArg UInt64.toNat (rClean.readU64 recMem (by decide)).symm),
      rb8.2.2.2.1.trans (rClean.readU32 recMem (by decide)).symm,
      rb8.2.2.2.2.1.trans (rClean.readPubkey recMem (by decide)).symm,
      rb8.2.2.2.2.2.trans (congrArg UInt64.toNat (pClean.readU64 poolMem (by decide)).symm)⟩,
      p, (facts.1 1 wr recOwner).1, (slotClean 0).trans pf, others⟩
  · cases run
    have p := (TxCommitFrame.readback_of_header wp (headers 0 (nd 0))).1
    have r := (TxCommitFrame.readback_of_header wr (headers 1 (nd 1))).1
    exact ⟨ins_liquidity_commit_readback p r poolSize recSize (fun _ _ => rfl) (fun _ _ => rfl),
      p, r, (fun _ _ => rfl), deposit_other_accounts (pool := pool) b nd headers before
        (AgaveAuto.accountFrame_of_avoid b.hB (pid := progId) rfl outside
          (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i _ => ⟨i, rfl⟩)))
        (fun j writable => Or.inl ⟨(TxCommitFrame.readback_of_header writable (headers j (nd j))).1,
          fun _ _ => rfl⟩)⟩

open MathSpecs
open LeanSVM.Input
open WireAuto.CpiBufAuto (inAccMem_sub)

private def CfgEq (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

private theorem withdraw_mulDiv_linked (a b d q : UInt64) (s t : SvmState)
    (run : Math.mulDiv64 a b d s = .ok q t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  rcases MathSpecs.mulDiv64_state_eq a b d q s t run with rfl | rfl
  all_goals rfl

private theorem withdraw_getClock_linked {s t : SvmState} {slot : UInt64}
    (room : 41 ≤ s.stackSp.toNat) (run : LeanSVM.getClockSlot s = .ok slot t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold LeanSVM.getClockSlot LeanSVM.getClock at run
  svm_symexec run using [sysGetClock]
  all_goals try exact Nat.le_trans (by decide) room
  unfold sysGetClock at hclock
  split at hclock
  · cases hclock
    exact hs₁ ▸ rfl
  · split at hclock
    · cases hclock
    · cases hclock
      exact hs₁ ▸ rfl

private theorem ins_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h
private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t :=
  let ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  let ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot room
    ((bind_ok_iff ..).mpr ⟨v, u, ins_getClockSlot_eq v s u hc, hf⟩)
  ⟨w, ⟨SvmMetaPres.getClockSlot.cpiHandler hw, withdraw_getClock_linked room hw⟩, hF, hS, hn⟩
private theorem exitCapOfRun {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : StackRoom s 49) (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ CfgEq s u ∧
      (delay = 0 → c = 0xFFFFFFFFFFFFFFFF) ∧ (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat ∧
        c.toNat = MathSpecs.floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧ f c u = .ok r t := by
  unfold exitCapLimit at run
  svm_symexec +split run using [ins_clock]
  · refine ⟨_, _, hframe, hstack,
    ⟨(mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans hgetClockSlot.1,
      (withdraw_mulDiv_linked _ _ _ _ _ _ hmulDiv).trans hgetClockSlot.2⟩,
      fun h0 => absurd (h0 ▸ hc) (by decide), fun (hv : SpanValid rData InsRecOff.size) _ =>
      ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2, ?_⟩, run⟩
    rwa [show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close] at hmulDiv_2
  · exact ⟨_, _, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, fun _ => rfl,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hc, run⟩
private theorem readLiveCash {β : Type} {c : Bool} {m off : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (if c = true then loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h ⊢
    exact h
  · simp only [↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h
private theorem withdrawCooldown {s s' : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM Unit}
    (room : 41 ≤ s.stackSp.toNat) (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok () s') :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ CfgEq s u ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok () s' := by
  svm_symexec +split h using [ins_clock]
  · exact ⟨s₁, hframe, hstack, hgetClockSlot, fun _ => u64_add_toNat_noWrap hadd ▸ UInt64.le_iff_toNat_le.mp hreq, h⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩

private theorem ins_peek_readonly {input : Ptr} {s t : SvmState} {kind : UInt8}
    (run : InsuranceModule.peekPoolKind input s = .ok kind t) : t = s := by
  unfold InsuranceModule.peekPoolKind at run
  svm_symexec run
  split at run
  · svm_symexec run
    exact hpost
  · cases run
    rfl

private theorem bundle_acct_size_toNat {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} (nd : b.nonDup i = true) :
    (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
  UInt64.toNat_ofNat_of_lt' (by
    change (b.acct i).data.size < 2 ^ 64
    have := (b.slot_info nd).2.1
    omega)

private theorem bundle_readU32 {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {initial : SvmState}
    (initialMem : initial.mem = (serializeTx c metas signers ix pid).mem)
    (i : Nat) (hi : i < n) (nd : b.nonDup ⟨i, hi⟩ = true) (off : UInt64)
    (fit : off.toNat + 4 ≤ (b.acct ⟨i, hi⟩).data.size) :
    initial.readU32 (b.dataPtr i + off) = byteArrayReadU32 (b.acct ⟨i, hi⟩).data off.toNat := by
  have v := AccMemUnchanged.readU32 (fun x _ => congrFun initialMem.symm x)
    (b.slot_spanValid nd).1 (off := off) (by rwa [bundle_acct_size_toNat b nd])
  apply v.symm.trans
  simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
    TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key,
    TxSlotBundle.accMeta] using serializeTx_slot_readU32 c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le hi b.hLen) (b.hNonDup ⟨i, hi⟩ nd) off.toNat fit

private theorem bundle_readU64 {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {initial : SvmState}
    (initialMem : initial.mem = (serializeTx c metas signers ix pid).mem)
    (i : Nat) (hi : i < n) (nd : b.nonDup ⟨i, hi⟩ = true) (off : UInt64)
    (fit : off.toNat + 8 ≤ (b.acct ⟨i, hi⟩).data.size) :
    initial.readU64 (b.dataPtr i + off) = byteArrayReadU64 (b.acct ⟨i, hi⟩).data off.toNat := by
  have v := AccMemUnchanged.readU64 (fun x _ => congrFun initialMem.symm x)
    (b.slot_spanValid nd).1 (off := off) (by rwa [bundle_acct_size_toNat b nd])
  apply v.symm.trans
  simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
    TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key,
    TxSlotBundle.accMeta] using serializeTx_slot_readU64 c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le hi b.hLen) (b.hNonDup ⟨i, hi⟩ nd) off.toNat fit

private theorem bundle_readPubkey {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {initial : SvmState}
    (initialMem : initial.mem = (serializeTx c metas signers ix pid).mem)
    (i : Nat) (hi : i < n) (nd : b.nonDup ⟨i, hi⟩ = true) (off : UInt64)
    (fit : off.toNat + 32 ≤ (b.acct ⟨i, hi⟩).data.size) :
    readPubkey initial (b.dataPtr i + off) = byteArrayReadPubkey (b.acct ⟨i, hi⟩).data off.toNat := by
  have v := AccMemUnchanged.readPubkey (fun x _ => congrFun initialMem.symm x)
    (b.slot_spanValid nd).1 (off := off) (by rwa [bundle_acct_size_toNat b nd])
  apply v.symm.trans
  simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
    TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key,
    TxSlotBundle.accMeta] using serializeTx_slot_readPubkey c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le hi b.hLen) (b.hNonDup ⟨i, hi⟩ nd) off.toNat fit

private theorem withdraw_ledger_commit {pid tracked : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    (b : TxSlotBundle c metas signers instruction pid 10)
    {initial written final : SvmState} {keys : List Pubkey} {dead : Nat} {burn : UInt64}
    (nd : ∀ i, b.nonDup i = true)
    (initialMem : initial.mem = (serializeTx c metas signers instruction pid).mem)
    (poolOwner : (b.acct 0).owner = pid) (recOwner : (b.acct 1).owner = pid)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : (b.acct 1).data.size = InsRecOff.size.toNat)
    (receiptMagic : initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT)
    (receiptBinding : readPubkey initial (b.dataPtr 1 + InsRecOff.pool) = b.key 0)
    (burnCovered : burn ≤ initial.readU64 (b.dataPtr 1 + InsRecOff.shares))
    (receiptCovered : initial.readU64 (b.dataPtr 1 + InsRecOff.shares) ≤
      initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares))
    (totalField : written.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) =
      initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) - burn)
    (sharesField : written.readU64 (b.dataPtr 1 + InsRecOff.shares) =
      initial.readU64 (b.dataPtr 1 + InsRecOff.shares) - burn)
    (queueField : written.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
      if initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) > 0 then
        initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) - burn
      else initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares))
    (queueCovered : initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) ≠ 0 →
      burn.toNat ≤ (initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat)
    (delayField : written.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
      initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots))
    (magicField : written.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT)
    (bindingField : readPubkey written (b.dataPtr 1 + InsRecOff.pool) = b.key 0)
    (poolMagicField : written.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL)
    (readback : DepositReadback b written final)
    (poolRead : TxCommitFrame.SlotReadback b final 0) (recRead : TxCommitFrame.SlotReadback b final 1)
    (poolFrame : AccMemUnchanged written final (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size))
    (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (InsRecBound pid tracked (commitTx c metas signers final) k ↔ InsRecBound pid tracked c k))
    (owned : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = pid →
      ∃ a', (commitTx c metas signers final).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (inv : InsShareLedgerInv pid tracked keys dead c) :
    InsShareLedgerInv pid tracked keys dead (commitTx c metas signers final) ∧
      InsWithdrawPending c (commitTx c metas signers final) keys tracked (b.key 0) (b.key 1) burn.toNat := by
  have recFits := Nat.le_of_eq recSize.symm
  have magicRead := bundle_readU32 b initialMem 1 (by decide) (nd 1) InsRecOff.magic (Nat.le_trans (by decide) recFits)
  have bindingRead :=
    bundle_readPubkey b initialMem 1 (by decide) (nd 1) InsRecOff.pool (Nat.le_trans (by decide) recFits)
  have sharesRead :=
    bundle_readU64 b initialMem 1 (by decide) (nd 1) InsRecOff.shares (Nat.le_trans (by decide) recFits)
  have pendingRead := bundle_readU64 b initialMem 1 (by decide) (nd 1) InsRecOff.pendingWithdrawShares
    (Nat.le_trans (by decide) recFits)
  have totalRead :=
    bundle_readU64 b initialMem 0 (by decide) (nd 0) InsPoolOff.totalShares (Nat.le_trans (by decide) poolSize)
  have delayRead := bundle_readU64 b initialMem 0 (by decide) (nd 0) InsPoolOff.withdrawDelaySlots
    (Nat.le_trans (by decide) poolSize)
  have oldLookup := SlotFrameAuto.present_of_data_size_pos (c := c) (k := b.key 1) (by
    change 0 < (b.acct 1).data.size
    rw [recSize]
    decide)
  have oldReceipt : InsRecBound pid (b.key 0) c (b.key 1) :=
    ⟨b.acct 1, oldLookup, recOwner, recSize, magicRead.symm.trans receiptMagic,
      bindingRead.symm.trans receiptBinding⟩
  have covered : burn.toNat ≤ insSharesOf c (b.key 1) := by
    have bound := UInt64.le_iff_toNat_le.mp burnCovered
    rwa [show initial.readU64 (b.dataPtr 1 + InsRecOff.shares) =
      byteArrayReadU64 (b.acct 1).data InsRecOff.shares.toNat from sharesRead] at bound
  have totalWritten : (written.readU64 (b.dataPtr 0 + InsPoolOff.totalShares)).toNat =
      insTotalShares c (b.key 0) - burn.toNat := by
    rw [totalField, u64_sub_toNat_noWrap
      (Nat.le_trans (UInt64.le_iff_toNat_le.mp burnCovered) (UInt64.le_iff_toNat_le.mp receiptCovered)),
      totalRead]
    rfl
  have sharesWritten : (written.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat =
      insSharesOf c (b.key 1) - burn.toNat := by
    rw [sharesField, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp burnCovered), sharesRead]
    rfl
  have pendingWritten : (written.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat =
      if insDelayOf c (b.key 0) = 0 then insPendingOf c (b.key 1)
      else insPendingOf c (b.key 1) - burn.toNat := by
    rw [queueField, pending_toNat_sub queueCovered]
    rw [show insDelayOf c (b.key 0) =
      (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat from by
        rw [delayRead]
        rfl]
    rw [pendingRead]
    rfl
  have poolPostMagic : byteArrayReadU32 ((commitTx c metas signers final).acctOrEmpty (b.key 0)).data 0 =
      MAGIC_INS_POOL := by
    rw [poolRead.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide : 4 ≤ InsPoolOff.size.toNat) poolSize) (by
        have := poolRead.span_valid.2
        omega)]
    exact (poolFrame.readU32 (b.slot_spanValid (nd 0)).1 (off := InsPoolOff.magic) (by
      rw [bundle_acct_size_toNat b (nd 0)]
      exact Nat.le_trans (by decide) poolSize)).symm.trans poolMagicField
  obtain ⟨totalPost, sharesPost, pendingPost, magicPost, bindingPost, delayPost⟩ := readback
  refine ins_withdraw_ledger_cases (target := b.key 0) (rec := b.key 1) (burn := burn.toNat) inv
    poolSize (poolRead.data_size_eq ▸ poolSize) (fun trackedEq => by
      obtain ⟨oldPool, lookup, _, size, _⟩ := inv.poolLive
      have account : b.acct 0 = oldPool := by
        change c.acctOrEmpty (b.key 0) = oldPool
        rw [trackedEq, AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
      exact ⟨_, poolRead.lookup, poolRead.owner_eq.trans poolOwner,
        poolRead.data_size_eq.trans (congrArg (fun a => a.data.size) account |>.trans size), poolPostMagic⟩)
    recSize oldReceipt ⟨_, recRead.lookup, recRead.owner_eq.trans recOwner, recRead.data_size_eq.trans recSize,
      magicPost.trans magicField, bindingPost.trans bindingField⟩
    identity owned covered (totalPost.trans totalWritten) (sharesPost.trans sharesWritten)
    (pendingPost.trans pendingWritten) (fun nz => by
      have bound := queueCovered (fun eq => nz (by
        rw [show insDelayOf c (b.key 0) =
          (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat from
          (congrArg UInt64.toNat delayRead).symm, eq]
        rfl))
      rwa [show initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
        byteArrayReadU64 (b.acct 1).data InsRecOff.pendingWithdrawShares.toNat from pendingRead] at bound)
    (delayPost.trans (by
      rw [delayField]
      exact congrArg UInt64.toNat delayRead))

private theorem withdraw_field_readbacks {s cool priced s₃ s₄ s₅ written : SvmState}
    {p r : Ptr} {burn minimum : UInt64}
    (poolSpan : SpanValid p InsPoolOff.size) (recSpan : SpanValid r InsRecOff.size)
    (separate : spansDisjoint p InsPoolOff.size r InsRecOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (preCool : SymExec.SymFrame (fun _ => False) s cool)
    (prePrice : SymExec.SymFrame (fun _ => False) s priced)
    (storeShares : s₃ = priced.writeU64 (r + InsRecOff.shares)
      (s.readU64 (r + InsRecOff.shares) - burn))
    (storeMinimum : s₄ = s₃.writeU64 (r + InsRecOff.minShares) minimum)
    (storeTotal : s₅ = s₄.writeU64 (p + InsPoolOff.totalShares)
      (s.readU64 (p + InsPoolOff.totalShares) - burn))
    (queueFrame : SymExec.SymFrame (SymExec.WSpan (r + InsRecOff.pendingWithdrawShares) 40) s₅ written)
    (pending : written.readU64 (r + InsRecOff.pendingWithdrawShares) =
      if cool.readU64 (p + InsPoolOff.withdrawDelaySlots) > 0 then
        s₅.readU64 (r + InsRecOff.pendingWithdrawShares) - burn
      else s₅.readU64 (r + InsRecOff.pendingWithdrawShares)) :
    cool.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) ∧
      cool.readU64 (r + InsRecOff.pendingWithdrawShares) = s.readU64 (r + InsRecOff.pendingWithdrawShares) ∧
      written.readU64 (p + InsPoolOff.totalShares) = s.readU64 (p + InsPoolOff.totalShares) - burn ∧
      written.readU64 (r + InsRecOff.shares) = s.readU64 (r + InsRecOff.shares) - burn ∧
      written.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) ∧
      written.readU32 (r + InsRecOff.magic) = s.readU32 (r + InsRecOff.magic) ∧
      readPubkey written (r + InsRecOff.pool) = readPubkey s (r + InsRecOff.pool) ∧
      written.readU32 (p + InsPoolOff.magic) = s.readU32 (p + InsPoolOff.magic) ∧
      written.readU64 (r + InsRecOff.pendingWithdrawShares) =
        if s.readU64 (p + InsPoolOff.withdrawDelaySlots) > 0 then
          s.readU64 (r + InsRecOff.pendingWithdrawShares) - burn
        else s.readU64 (r + InsRecOff.pendingWithdrawShares) := by
  have oldDelay : cool.readU64 (p + InsPoolOff.withdrawDelaySlots) =
      s.readU64 (p + InsPoolOff.withdrawDelaySlots) := by svm_pres_close
  have oldPending : cool.readU64 (r + InsRecOff.pendingWithdrawShares) =
      s.readU64 (r + InsRecOff.pendingWithdrawShares) := by svm_pres_close
  have beforePending : s₅.readU64 (r + InsRecOff.pendingWithdrawShares) =
      s.readU64 (r + InsRecOff.pendingWithdrawShares) := by svm_pres_close
  exact ⟨oldDelay, oldPending, by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by simpa only [oldDelay, beforePending] using pending⟩

private theorem withdraw_bind_accounting {pid tracked : Pubkey} {c post : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    {hCpi : VerifyCpiHandler} {initial : SvmState} {a : InsLiquidityAccounts}
    {keys : List Pubkey} {dead : Nat} (b : TxSlotBundle c metas signers instruction pid 10)
    (bounds : AgaveTxBounds c metas signers instruction)
    (initialEq : serializeTxWithCpi c metas signers instruction pid hCpi = initial)
    (admission : InsLiquidityAdmission a ACC_MEM_LO initial)
    (ledger : InsShareLedgerInv pid tracked keys dead post ∧
      InsWithdrawPending c post keys tracked (b.key 0) (b.key 1)
        (initial.readU64 (a.ix.ptr + 1)).toNat) :
    InsShareLedgerInv pid tracked keys dead post ∧
      let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some target ∧
        (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        InsWithdrawPending c post keys tracked target receiptKey (byteArrayReadU64 instruction 1).toNat := by
  have metaKey (i : Nat) (hi : i < 10) : (metas[i]?).map TxAccMeta.key = some (b.key ⟨i, hi⟩) := by
    simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (by
      have := b.hLen
      omega)]
    rfl
  have decoded : initial.readU64 (a.ix.ptr + 1) = byteArrayReadU64 instruction 1 := by
    subst initial
    have parsedEq := (SvmStep.ok.inj ((serializeTxWithCpi_valid_input_of_bounds c metas signers
      instruction pid hCpi bounds).parseIxOnly_valid.symm.trans admission.parsed.1)).1
    have sliceEq := congrArg (fun r => r.2.2.1) parsedEq
    change _ = a.ix at sliceEq
    have fits := admission.parsed.2.2.1
    rw [← sliceEq] at fits ⊢
    change 9 ≤ (UInt64.ofNat instruction.size).toNat at fits
    rw [UInt64.toNat_ofNat'] at fits
    exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _)
      (Nat.le_trans fits (Nat.mod_le _ _))
  refine ⟨ledger.1, ?_⟩
  dsimp only
  have targetMeta : (metas[0]?).map TxAccMeta.key = some (b.key 0) := metaKey 0 (by decide)
  have recMeta : (metas[1]?).map TxAccMeta.key = some (b.key 1) := metaKey 1 (by decide)
  rw [targetMeta, recMeta]
  exact ⟨rfl, rfl, by simpa only [Option.getD, decoded] using ledger.2⟩

private theorem withdraw_success_preserves {pid tracked : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers instruction) (env : CpiAgaveStrict pid hCpi)
    (run : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers instruction pid hCpi) = .ok () t)
    (inv : InsShareLedgerInv pid tracked keys dead c) :
    InsShareLedgerInv pid tracked keys dead (commitTx c metas signers t) ∧
      let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some target ∧
        (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        InsWithdrawPending c (commitTx c metas signers t) keys tracked target receiptKey
          (byteArrayReadU64 instruction 1).toNat := by
  generalize initialEq : serializeTxWithCpi c metas signers instruction pid hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers instruction pid).mem := by
    rw [← initialEq]
    rfl
  have room : MathSpecs.StackRoom initial 1000 := by
    rw [← initialEq]
    exact ⟨by
      change 1000 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  have initialEnv : CpiAgaveStrict pid initial.cpiHandler := by
    rw [← initialEq]
    exact env
  have initialLinked : initial.linkedCalleeProgs = [] := by
    rw [← initialEq]
    rfl
  unfold InsuranceModule.handleWithdraw at run
  obtain ⟨kind, u, peek, run⟩ := (bind_ok_iff ..).mp run
  have same := ins_peek_readonly peek
  subst u
  unfold InsuranceModule.handleWithdrawK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  replace run := TypedInsuranceSpecs.withdrawMinRead run
  svm_symexec run
  let a : InsLiquidityAccounts :=
    ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
  have admission : InsLiquidityAdmission a ACC_MEM_LO initial :=
    ⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
     by simp only [a, List.forall_mem_cons]
        exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3,
          hrequireNonDup_4, hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7,
          hrequireNonDup_8, hrequireNonDup_9, fun _ m => False.elim (List.not_mem_nil m)⟩,
     hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6⟩
  have admissionTx := admission
  rw [← initialEq] at admissionTx
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds admissionTx
  have initialHeader (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have hdr (i : Fin 10) := b.slot_hdr_info_of_unchanged (nd i) (initialHeader i)
  have programInitial : readPubkey initial a.program = pid := by
    rw [eprogram, ← initialEq]
    change readPubkey b.sPre b.progIdPtr = pid
    exact serializeTx_progId_eq c metas signers instruction pid bounds
  have hdr0 := hdr 0
  have hdr1 := hdr 1
  simp only [Fin.val_zero, Fin.val_one] at hdr0 hdr1
  have poolOwner : (b.acct 0).owner = pid :=
    hdr0.2.1.symm.trans (by rw [← epool, admission.poolOwner, programInitial])
  have recOwner : (b.acct 1).owner = pid := by
    have owner : accOwner initial a.receipt = readPubkey initial a.program := hreq_11
    rw [erec, hdr1.2.1, programInitial] at owner
    exact owner
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size := by
    have bound := UInt64.le_iff_toNat_le.mp admission.poolSize
    rwa [epool, hdr0.2.2.1, bundle_acct_size_toNat b (nd 0)] at bound
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat := by
    have length : initial.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = InsRecOff.size := by
      rw [← erec]
      exact hreq_12
    rw [hdr1.2.2.1] at length
    exact (bundle_acct_size_toNat b (nd 1)).symm.trans (congrArg UInt64.toNat length)
  have recFits := Nat.le_of_eq recSize.symm
  have layout := deposit_bundle_layout b nd epool erec eowner poolSize recFits
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have keyPool : accKey initial a.pool = b.key 0 := by
    rw [epool]
    exact hdr0.1
  have writable (i : Fin 10) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem, TxSlotBundle.sPre] using flag)⟩
  obtain ⟨cool, coolFrame, coolStep, coolCfg, _, run⟩ := withdrawCooldown (by
    have := room.1
    omega) run
  svm_symexec run using [exitCapOfRun]
  replace run := readLiveCash run
  svm_symexec run using [commitExitQueue_step]
  have effectFrame : MemStackOr initial cool₆ (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) := by
    have frame : MemStackOr initial cool₆ (fun x => inSpan pool.dataPtr InsPoolOff.size x ∨
        inSpan (AccountView.dataPtr receipt) InsRecOff.size x) := by svm_pres_close
    simpa only [← epoolData, ← erecData, a] using frame
  have dirty : MemStackOr b.sPre cool₆ (b.inDirtyDataSlots [0, 1]) := fun x out =>
    (effectFrame x (fun hit => out (hit.imp id (fun h => h.elim
      (fun h0 => ⟨0, by simp, nd 0, h0.1, Nat.lt_of_lt_of_le h0.2
        (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩)
      (fun h1 => ⟨1, by simp, nd 1, h1.1, Nat.lt_of_lt_of_le h1.2
        (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩))))).trans
      (congrFun initialMem x)
  have headers (i : Fin 10) (canon : b.nonDup i = true) :=
    b.hdr_unchanged_of_inDirtyDataSlots dirty canon
  have beforeFrame := ins_deposit_pre_commit_frame (nd 0) (nd 1) poolSize recFits initialMem effectFrame
  have suffixRoom : MathSpecs.StackRoom cool₆ 849 :=
    ⟨by have := room.1
        have := coolStep.1
        have := hstack.1
        omega, Nat.le_trans hstack.2 (Nat.le_trans coolStep.2 room.2)⟩
  have cfg : CfgEq initial cool₆ :=
    ⟨by rw [hcommitExitQueue, hcool₅, hcool₄, hcool₃]
        exact (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans
          (hexitCapLimit.1.trans coolCfg.1),
     by rw [hcommitExitQueue_1, hcool₅, hcool₄, hcool₃]
        exact (withdraw_mulDiv_linked _ _ _ _ _ _ hmulDiv).trans (hexitCapLimit.2.trans coolCfg.2)⟩
  let payout := if livePayout ≤ capLimit then livePayout else capLimit
  let cash := if
      (decide (readPubkey cool₁ (AccountView.ownerPtr mkt) = readPubkey cool₁ (AccountView.keyPtr percProg)) &&
        decide (cool₁.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
        cool₁.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        cool₁.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
          cool₁.readU64 (pool.dataPtr + InsPoolOff.marketId)) then
      cool₁.readU64 (AccountView.dataPtr mkt + poolCashOff kind) else 0
  have grouped : (WithdrawSuffix a kind payout >>= fun _ =>
      log64 EVT_INS_WITHDRAW (initial.readU64 (ix.ptr + 1)) payout
        (initial.readU64 (pool.dataPtr + InsPoolOff.totalShares) - initial.readU64 (ix.ptr + 1)) cash)
      cool₆ = .ok () t := by
    unfold WithdrawSuffix
    by_cases hp : payout > 0
    · simpa only [a, payout, cash, hp, ite_true, bind_assoc] using run
    · simpa only [a, payout, cash, hp, ite_false, pure_bind] using run
  obtain ⟨⟨⟩, final, suffix, logged⟩ := (bind_ok_iff ..).mp grouped
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  rw [deposit_commit_mem c metas signers loggedMem]
  obtain ⟨readback, poolRead, recRead, poolFrame, identity, owned⟩ :=
    withdraw_suffix_effect (pool := tracked) b nd epool erec edex emarket etoken emint evault etokProg ecore
      suffixRoom (cfg.1 ▸ initialEnv) (cfg.2.trans initialLinked) headers beforeFrame dirty
      (writable 0 (epool ▸ admission.poolWritable)) (writable 1 (erec ▸ admission.receiptWritable))
      poolOwner recOwner poolSize recFits suffix
  obtain ⟨oldDelay, oldPending, totalField, sharesField, delayField, magicEq, bindingEq,
    poolMagicEq, queueField⟩ := withdraw_field_readbacks layout.poolSpan layout.receiptSpan layout.separate
      room.2 coolFrame (coolFrame.trans_false_left (hF₁.trans_false_left hF₂))
      hcool₃ hcool₄ hcool₅ hF₆ (hcommitExitQueue_2 layout.receiptSpan)
  have queueCovered : initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) ≠ 0 →
      (initial.readU64 (ix.ptr + 1)).toNat ≤
        (initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat := fun nz => by
    have pos : 0 < (cool.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat := by
      rw [oldDelay, epoolData]
      exact Nat.pos_of_ne_zero (fun eq => nz (UInt64.toNat_inj.mp eq))
    have bound := (hexitCapLimit_2 layout.receiptSpan pos).2.1
    rwa [oldPending, erecData] at bound
  apply withdraw_bind_accounting (a := a) b bounds initialEq admission
  apply withdraw_ledger_commit b nd initialMem poolOwner recOwner poolSize recSize
    (by simpa only [← erecData] using hreq_13)
    (by simpa only [← erecData] using hreq_14.trans keyPool)
    (burn := initial.readU64 (ix.ptr + 1))
  · simpa only [← erecData] using hreq_18
  · simpa only [← erecData, ← epoolData] using hreq_17
  · simpa only [← epoolData] using totalField
  · simpa only [← erecData] using sharesField
  · simpa only [← erecData, ← epoolData] using queueField
  · exact queueCovered
  · simpa only [← epoolData] using delayField
  · simpa only [← erecData] using magicEq.trans hreq_13
  · simpa only [← erecData] using bindingEq.trans (hreq_14.trans keyPool)
  · simpa only [← epoolData] using poolMagicEq.trans hreq_6
  · exact readback
  · exact poolRead
  · exact recRead
  · exact poolFrame
  · exact identity
  · exact owned
  · exact inv

/-- Compiled opcode 2 preserves exact dead shares for both pool kinds, with or without a Core CPI.
The queue delay selects instant or queued burns, and failed handlers roll the transaction back. -/
theorem ins_compiled_withdraw_accounting {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      (match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
      | .err _ _ => insPendingSum
          (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys =
            insPendingSum c keys
      | .ok _ _ =>
        let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
        let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
        (metas[0]?).map TxAccMeta.key = some target ∧
          (metas[1]?).map TxAccMeta.key = some receiptKey ∧
          InsWithdrawPending c
            (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)
            keys pool target receiptKey (byteArrayReadU64 ix 1).toNat) := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases dispatched : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact ⟨inv, rfl⟩
  | ok _ _ =>
    exact withdraw_success_preserves bounds env
      (withdraw_dispatch_step bounds nonempty opcode dispatched) inv

/-- Withdrawal preserves the exact dead amount and complete ledger. -/
theorem ins_compiled_withdraw_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  (ins_compiled_withdraw_accounting bounds env nonempty opcode inv).1

/-- Every compiled dispatch preserves complete receipt enumeration, exact supply and queue coverage.
Only the first deposit can change the reserved dead-share amount. -/
theorem ins_compiled_dispatch_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead'
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  by_cases short : ix.size = 0
  · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
    exact ⟨keys, dead, inv, Or.inr rfl⟩
  have nonempty : 0 < ix.size := by omega
  by_cases deposit : byteArrayRead ix 0 = 1
  · obtain ⟨ks, d, ledger, fixed, _⟩ :=
      Percolator.Verify.TypedShareLedgerInsDeposit.ins_compiled_deposit_preserves
        bounds env nonempty deposit inv
    exact ⟨ks, d, ledger, fixed⟩
  by_cases withdraw : byteArrayRead ix 0 = 2
  · exact ⟨keys, dead, ins_compiled_withdraw_preserves bounds env nonempty withdraw inv, Or.inr rfl⟩
  obtain ⟨keys', ledger⟩ :=
    ins_compiled_nonliquidity_preserves bounds env (Or.inr ⟨deposit, withdraw⟩) inv
  exact ⟨keys', dead, ledger, Or.inr rfl⟩

/-- Inductive preservation across compiled dispatch, slot ticks and external non-module transactions.
`ins_compiled_trace_state_changing_witness` below exhibits a compiled trace that changes supply. -/
theorem ins_compiled_trace_preserves_shareLedgerInv {progId pool : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat}
    (trace : InsCompiledTraceNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, Or.inr rfl⟩
  | snoc _ step ih =>
    rename_i middleChain finalChain prior
    obtain ⟨middleKeys, middleDead, middle, fixed⟩ := ih
    have next : ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' finalChain ∧
        (middleDead = 0 ∨ dead' = middleDead) := by
      cases step with
      | execute metas signers ix hCpi bounds env _ =>
        exact ins_compiled_dispatch_preserves bounds env middle
      | external _ different _ _ _ run =>
        exact ⟨middleKeys, middleDead, ins_external_preserves different run middle, Or.inr rfl⟩
      | frame accounts =>
        exact ⟨middleKeys, middleDead, ins_frame_preserves accounts middle, Or.inr rfl⟩
    obtain ⟨finalKeys, finalDead, final, nextFixed⟩ := next
    exact ⟨finalKeys, finalDead, final,
      fixed.elim Or.inl (fun h => h ▸ nextFixed)⟩

/-- Every post-bootstrap compiled transaction preserves the exact reserved dead amount. -/
theorem ins_compiled_dispatch_dead_immutable {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c)
    (bootstrapped : dead ≠ 0 ∨ insTotalShares c pool ≠ 0) :
    ∃ keys', InsShareLedgerInv progId pool keys' dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have nonzero : dead ≠ 0 := bootstrapped.elim id fun ht => by
    rcases inv.phase with virgin | reserved
    · exact False.elim (ht virgin.2)
    · have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
      omega
  obtain ⟨ks, d, ledger, fixed⟩ := ins_compiled_dispatch_preserves bounds env inv
  exact ⟨ks, (fixed.resolve_left nonzero) ▸ ledger⟩

/-- Any post-ledger of a post-bootstrap dispatch has precisely the same dead amount. -/
theorem ins_compiled_dispatch_exact_dead {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c)
    (bootstrapped : dead ≠ 0 ∨ insTotalShares c pool ≠ 0)
    (after : InsShareLedgerInv progId pool keys' dead'
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)) : dead' = dead :=
  let ⟨_, ledger⟩ := ins_compiled_dispatch_dead_immutable bounds env inv bootstrapped
  ledger.dead_unique_keys after

/-- Across any strict trace starting after bootstrap, dead shares are strictly immutable.
The equality applies to every valid post-ledger, independently of its enumeration order. -/
theorem ins_compiled_trace_dead_immutable {progId pool : Pubkey} {c c' : Chain}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (trace : InsCompiledTraceNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c)
    (nonzero : dead ≠ 0) (after : InsShareLedgerInv progId pool keys' dead' c') : dead' = dead := by
  obtain ⟨ks, d, ledger, fixed⟩ := ins_compiled_trace_preserves_shareLedgerInv trace inv
  exact (fixed.resolve_left nonzero ▸ ledger).dead_unique_keys after

private theorem sumMap_le {keys : List Pubkey} {f g : Pubkey → Nat}
    (bound : ∀ k ∈ keys, g k ≤ f k) : (keys.map g).sum ≤ (keys.map f).sum := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have head := bound k List.mem_cons_self
    have tail := ih (fun x hx => bound x (List.mem_cons_of_mem k hx))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A receipt containing the entire live share mass and no pending shares leaves the aggregate queue empty. -/
theorem ins_pendingSum_eq_zero_of_full_receipt {progId pool rec : Pubkey}
    {c : Chain} {keys : List Pubkey} {dead : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (member : rec ∈ keys) (full : insSharesSum c keys = insSharesOf c rec)
    (zero : insPendingOf c rec = 0) : insPendingSum c keys = 0 := by
  let rest := fun k => if k = rec then 0 else insSharesOf c k
  have removed := sumMap_replace (f := insSharesOf c) (g := rest) inv.receipts.nodup member
    (fun k _ different => by simp only [rest, different, ite_false])
  have atRec : rest rec = 0 := by simp only [rest, ite_true]
  have empty : (keys.map rest).sum = 0 := by
    change (keys.map (insSharesOf c)).sum = insSharesOf c rec at full
    omega
  have aggregate := sumMap_le (keys := keys) (f := rest) (g := insPendingOf c) fun k hk => by
    by_cases equal : k = rec
    · subst k
      rw [zero, atRec]
      exact Nat.le_refl _
    · simpa only [rest, equal, ite_false] using inv.pending_le k hk
  change insPendingSum c keys ≤ (keys.map rest).sum at aggregate
  omega

private theorem ins_bootstrap_readback_ledger {progId pool rec : Pubkey} {post : Chain}
    {keys : List Pubkey} {dead : Nat} (ledger : InsShareLedgerInv progId pool keys dead post)
    (live : InsRecBound progId pool post rec) (total : insTotalShares post pool = 100000)
    (shares : insSharesOf post rec = 99000) (pending : insPendingOf post rec = 0) :
    dead = DEAD_INS_SHARES.toNat ∧ insPendingSum post keys = 0 := by
  have member := ledger.receipts.complete rec live
  have covered := le_sumMap_of_mem (f := insSharesOf post) member
  change insSharesOf post rec ≤ insSharesSum post keys at covered
  have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  have equation := ledger.totalShares_eq
  have ⟨exactDead, full⟩ : dead = DEAD_INS_SHARES.toNat ∧ insSharesSum post keys = insSharesOf post rec := by
    rcases ledger.phase with virgin | fixed
    · omega
    · omega
  exact ⟨exactDead, ins_pendingSum_eq_zero_of_full_receipt ledger member full pending⟩

private def insuranceStrictAfter : Chain :=
  executeChainTxnWithCpi insuranceInitial (wk 203) InsuranceModule.dispatch insuranceMetas
    [wk 202, wk 207] depositIx (rejectSelfCpi (wk 203) externalIdentityCpi)

private theorem insurance_strict_trace : InsCompiledTraceNoSelf (wk 203) insuranceInitial insuranceStrictAfter :=
  .snoc (.refl _) (.execute insuranceInitial insuranceMetas [wk 202, wk 207] depositIx
    (rejectSelfCpi (wk 203) externalIdentityCpi) insurance_bounds
    (externalIdentityCpi_cpiAgaveStrict (by decide +kernel) (by decide +kernel)) (by decide +kernel))

/-- The four readbacks share one execution of `insuranceStrictAfter`; proving them as separate
`decide +kernel` goals re-ran the compiled deposit four times. -/
private theorem insurance_strict_readbacks :
    liveReceiptB insReceiptLayout (wk 203) (wk 201) insuranceStrictAfter (wk 202) = true ∧
    insTotalShares insuranceStrictAfter (wk 201) = 100000 ∧
    insSharesOf insuranceStrictAfter (wk 202) = 99000 ∧
    insPendingOf insuranceStrictAfter (wk 202) = 0 := by
  decide +kernel

/-- A strict compiled trace starts from a valid virgin ledger and changes supply.
The post-ledger is obtained by applying the full trace preservation theorem to that initial ledger. -/
theorem ins_compiled_trace_state_changing_witness :
    ∃ (progId pool : Pubkey) (before after : Chain) (keys' : List Pubkey),
      InsCompiledTraceNoSelf progId before after ∧ InsShareLedgerInv progId pool [] 0 before ∧
      before ≠ after ∧ insTotalShares before pool = 0 ∧
      InsShareLedgerInv progId pool keys' DEAD_INS_SHARES.toNat after ∧
      insTotalShares after pool = insSharesSum after keys' + DEAD_INS_SHARES.toNat ∧
      DEAD_INS_SHARES.toNat = 1000 ∧ insPendingSum after keys' = 0 := by
  have trace := insurance_strict_trace
  have initial := insurance_initial_ledger
  obtain ⟨ks, d, ledger, _⟩ := ins_compiled_trace_preserves_shareLedgerInv trace initial
  obtain ⟨strictLive, strictTotal, strictShares, strictPending⟩ := insurance_strict_readbacks
  obtain ⟨exactDead, pendingSum⟩ := ins_bootstrap_readback_ledger ledger
    (liveReceiptB_iff.mp strictLive) strictTotal strictShares strictPending
  have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  rw [exactDead] at ledger
  have zero : insTotalShares insuranceInitial (wk 201) = 0 := by decide +kernel
  have pos : 0 < insTotalShares insuranceStrictAfter (wk 201) := by
    have := ledger.totalShares_eq
    omega
  exact ⟨_, _, _, _, ks, trace, initial, fun eq => by
    rw [eq] at zero
    omega, zero, ledger, ledger.totalShares_eq, minimum, pendingSum⟩

/-- Positive reserved dead shares preclude equality with the sum of live receipt shares alone. -/
theorem ins_positive_dead_excludes_receipt_only_equality {progId pool : Pubkey} {c : Chain}
    {keys : List Pubkey} {dead : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (positive : 0 < dead) : insTotalShares c pool ≠ insSharesSum c keys := by
  have equation := inv.totalShares_eq
  omega

/-- The existing concrete compiled deposit has a nonzero reserved-share gap.
Its underlying execution readbacks were checked by `decide +kernel` in the imported trace module. -/
theorem ins_compiled_receipt_only_counterexample :
    ∃ (progId : Pubkey) (before after : Chain) (pool : Pubkey) (keys : List Pubkey),
      InsCompiledStep progId before after ∧
      insTotalShares after pool = insSharesSum after keys + DEAD_INS_SHARES.toNat ∧
      insTotalShares after pool ≠ insSharesSum after keys := by
  have reserved : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  have equation := ins_share_ledger_witness.1
  exact ⟨_, _, _, _, _, ins_compiled_deposit_witness, equation, by omega⟩

end Percolator.Verify.TypedShareLedgerInsWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerInsWithdraw."
