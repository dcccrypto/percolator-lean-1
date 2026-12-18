import Percolator.Verify.AbstractGovernanceSpecsCore
import LeanSVM.Verify.TxCpiWallAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-! ## 4. Record allocation: System-program calls only -/
/-- One System-program call: the trace grows by one invocation whose program key is `sysProg.key`. -/
abbrev SystemCall (sysProg : AccountView) (spent : Nat) (s t : SvmState) : Prop :=
  s.stackSp.toNat - spent ≤ t.stackSp.toNat ∧ ∃ inv, t.cpiTrace = s.cpiTrace ++ [inv] ∧ inv.progKeyPtr = keyPtr sysProg
set_option hygiene false in
/-- Closes `SystemCall` after `svm_symexec`: the preparation writes keep the CPI trace and the stack pointer of
    the allocation, and the successful invocation appends one entry whose program key is the header's. -/
local macro "system_call " defs:ident* : tactic => `(tactic| (
  unfold $defs* at run
  svm_symexec run
  repeat cases ‹_ = SvmStep.ok () _›
  subst_vars
  have sp : (s.stackSp - _).toNat - 0 ≤ _ := hstack.1
  exact ⟨by omega, _, (sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ hcpi).1 rfl,
    (memReadU64_eq_readU64 ..).trans hwriteInstruction_1.program⟩))
theorem transfer_trace {sysProg a b : AccountView} {l : UInt64} {s t : SvmState} (room : 200 ≤ s.stackSp.toNat)
    (run : systemTransfer sysProg a b l s = .ok () t) : SystemCall sysProg 200 s t := by
  system_call systemTransfer
theorem allocate_trace {sysProg a : AccountView} {size seeds : UInt64} {s t : SvmState}
    (room : 144 ≤ s.stackSp.toNat) (run : Token2022.systemAllocateWithSeeds sysProg a size seeds 4 s = .ok () t) :
    SystemCall sysProg 144 s t := by
  system_call Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup
theorem assign_trace {sysProg a : AccountView} {owner seeds : UInt64} {s t : SvmState}
    (room : 168 ≤ s.stackSp.toNat) (run : Token2022.systemAssignWithSeeds sysProg a owner seeds 4 s = .ok () t) :
    SystemCall sysProg 168 s t := by
  system_call Token2022.systemAssignWithSeeds Token2022.writeSignerGroup
/-- `allocTail` invokes only the System program: every invocation it appends to the CPI trace names
    `sysProg.key` as its program. -/
theorem allocTail_system_only {payer acc sysProg : AccountView} {progId buf : Ptr} {size lamports : UInt64}
    {s t : SvmState} (room : 512 ≤ s.stackSp.toNat)
    (run : allocTail payer acc sysProg progId size lamports buf s = .ok () t) :
    ∃ invs, t.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg := by
  unfold allocTail at run
  split at run
  case' isTrue =>
    obtain ⟨_, u, paid, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨sp, inv, grown, prog⟩ := transfer_trace (by omega) paid
  all_goals
    obtain ⟨_, w, sized, owned⟩ := (bind_ok_iff ..).mp run
    obtain ⟨sp₂, inv₂, grown₂, prog₂⟩ := allocate_trace (by omega) sized
    obtain ⟨-, inv₃, grown₃, prog₃⟩ := assign_trace (by omega) owned
  · exact ⟨[inv, inv₂, inv₃], by simp [*], by simp [*]⟩
  · exact ⟨[inv₂, inv₃], by simp [*], by simp [*]⟩
/-- What a successful record allocation checked in `s`, left untouched up to `mid` (the state handed to the
    System program) and invoked up to `s'`. The System program is pinned by its all-zero key, the record sits at
    the canonical program address of `[tag, k1, k2]`, the prefix writes no byte of the account input region (no
    realm, escrow, config, pool or token account) and invokes nothing, and every invocation of the whole
    instruction names `sysProg.key` as its program: no token-program call, so no `MintTo` and no transfer. -/
abbrev Allocated (s mid s' : SvmState) (acc sysProg : AccountView) (progId : Ptr) (tag : UInt32) (k1 k2 : Ptr)
    (len : UInt64) : Prop :=
  accKey s sysProg = systemProgId ∧ AtCanonicalPda s acc progId tag k1 k2 len ∧ WritesOnly s mid [] ∧
  mid.cpiTrace = s.cpiTrace ∧
  ∃ invs, s'.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg
theorem allocated {payer acc sysProg : AccountView} {progId k1 k2 buf : Ptr} {tag : UInt32}
    {len size lamports : UInt64} {s mid s' : SvmState} (hLo : 616 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (pre : allocPrefix acc sysProg progId tag k1 k2 len s = .ok buf mid)
    (tail : allocTail payer acc sysProg progId size lamports buf mid = .ok () s') :
    Allocated s mid s' acc sysProg progId tag k1 k2 len := by
  have run := pre
  unfold allocPrefix at pre run
  svm_symexec pre
  obtain ⟨-, run⟩ := SymExec.step_checkSystemProg run
  obtain ⟨b, u, derive, rest⟩ := (bind_ok_iff ..).mp run
  svm_symexec rest
  have quiet : mid.cpiTrace = s.cpiTrace := hpost ▸ derivePda_trace ⟨by omega, hHi⟩ derive
  exact ⟨hsysProg, atCanonicalPda (len := len) hF₁ hHi hderivePda hreq, fun x high _ =>
    input_mem_kept hF₁ hHi x (by omega), quiet, quiet ▸ allocTail_system_only (Nat.le_trans (by omega) hstack.1) tail⟩
theorem drainClosedAccount_effect {acc dest : AccountView} {s s' : SvmState}
    (h : drainClosedAccount acc dest s = .ok () s')
    (hAccLam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDestLam : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hMagic : (dataPtr acc).toNat + 4 ≤ 2 ^ 64)
    (hAccMagicDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dataPtr acc) 4)
    (hLamDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8)
    (hDestMagicDisj : spansDisjoint (dest + ABI.accLamportsOffset) 8 (dataPtr acc) 4) :
    s'.readU32 (dataPtr acc) = DEAD_MAGIC ∧
    s'.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) := by
  unfold drainClosedAccount at h
  svm_symexec h
  have _redundant := hAccMagicDisj
  rw [← UInt64.add_zero (dataPtr acc)] at hDestMagicDisj ⊢
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
abbrev DrainTargetChoice (_s : SvmState) (owner dest target : AccountView) (_ownerIdx : UInt8) : Prop :=
  target = dest ∨ target = owner
/-- What a successful `FinalizeProposal` checked in `s` and wrote in `s'`. -/
abbrev Finalized (s s' : SvmState) (prop realm mint : AccountView) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let r := GovRealm.read s (dataPtr realm)
  let supply := max p.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
  p.realm = readPubkey s (keyPtr realm) ∧ r.mint = readPubkey s (keyPtr mint) ∧
  p.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < p.votingEndSlot.toNat + r.votingPeriodSlots.toNat ∧ p.actionKind ≠ 3 ∧ p.passed = 0 ∧
  supply < 2 * p.yesVotes.toNat ∧ supply / 2 < p.yesVotes.toNat ∧
  (SpanValid (dataPtr prop) GovProposal.size → GovProposal.read s' (dataPtr prop) = { p with passed := 1 } ∧
    WritesOnly s s' [(dataPtr prop, GovProposal.size)])
theorem gov_finalize_requires_strict_majority_and_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleFinalizeProposal input s = .ok () s') :
    CpiHandlerFree (handleFinalizeProposal input) ∧ ∃ n prop ix progId realm mint,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧ Finalized s s' prop realm mint := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleFinalizeProposal checkRec at h
  svm_symexec h
  have majority := (strictMajority_iff ..).mp hreq_12
  exact ⟨_, _, _, _, _, _, hparse, hcursor, hcursor_1, hkey, hkey_1, hadd,
    MathAuto.toNat_add_eq hadd ▸ UInt64.lt_iff_toNat_lt.mp hreq_9, hreq_10, hreq_11, majority,
    Nat.div_lt_of_lt_mul majority, fun valid => ⟨by svm_struct_update, by close_writes_only hframe⟩⟩
/-- What a successful `VetoProposal` checked in `s` and wrote in `s'`. -/
abbrev Vetoed (s s' : SvmState) (vetoProp origProp realm mint : AccountView) : Prop :=
  let vp := GovProposal.read s (dataPtr vetoProp)
  let op := GovProposal.read s (dataPtr origProp)
  let r := GovRealm.read s (dataPtr realm)
  let supply := max vp.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
  readPubkey s (keyPtr vetoProp) ≠ readPubkey s (keyPtr origProp) ∧
  vp.realm = readPubkey s (keyPtr realm) ∧ op.realm = readPubkey s (keyPtr realm) ∧
  r.mint = readPubkey s (keyPtr mint) ∧ vp.actionKind = 3 ∧ op.actionKind ≠ 3 ∧
  vp.targetKey = readPubkey s (keyPtr origProp) ∧ vp.passed = 0 ∧ op.passed = 1 ∧
  vp.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < vp.votingEndSlot.toNat + r.votingPeriodSlots.toNat ∧
  0 < supply ∧ supply / 2 < vp.yesVotes.toNat ∧
  min op.yesVotes.toNat (supply - 1) < vp.yesVotes.toNat ∧
  (SpanValid (dataPtr vetoProp) GovProposal.size →
    SpanValid (dataPtr origProp) GovProposal.size →
    spansDisjoint (dataPtr vetoProp) GovProposal.size (dataPtr origProp) GovProposal.size →
    GovProposal.read s' (dataPtr vetoProp) = { vp with passed := 1 } ∧
    GovProposal.read s' (dataPtr origProp) = { op with passed := 2 } ∧
    WritesOnly s s' [(dataPtr vetoProp, GovProposal.size), (dataPtr origProp, GovProposal.size)])
theorem gov_veto_requires_strict_veto_majority_and_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoProposal input s = .ok () s') :
    CpiHandlerFree (handleVetoProposal input) ∧ ∃ n vetoProp ix progId origProp realm mint,
      parseIxOnly input s = .ok (n, vetoProp, ix, progId) s ∧
      nextCursor vetoProp s = .ok origProp s ∧ nextCursor origProp s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧ Vetoed s s' vetoProp origProp realm mint := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleVetoProposal finalizeEndSlot checkRec at h
  svm_symexec h
  have hmaj := (strictVetoMajority_iff ..).mp hreq_19
  exact ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_12, hkey, hkey_1, hkey_2, hreq_14,
    hreq_15, hkey_3, hreq_16, hreq_17, hadd, MathAuto.toNat_add_eq hadd ▸ UInt64.lt_iff_toNat_lt.mp hreq_18,
    hmaj.1, hmaj.2.1, hmaj.2.2, fun validVp validOp apart =>
      ⟨by svm_struct_update, by svm_struct_update, by close_writes_only hframe⟩⟩
/-- What a successful `CastVote` checked in `s` and wrote in `s'`. The vote record sits at the canonical address
    of `[TAG_GOV_VOTE, prop.key, voter.key]`, so a voter has exactly one record per proposal. The signer is the
    escrow owner, the escrow keeps its `amount` and `owner`, and its lock moves to exactly
    `max(unlockSlot, votingEndSlot)`. -/
abbrev VoteCast (s s' : SvmState) (prop escrow voteRec voter : AccountView) (progId : Ptr) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let e := VoteEscrow.read s (dataPtr escrow)
  let v := VoteRecord.read s (dataPtr voteRec)
  let vMagic := s.readU32 (dataPtr voteRec + VoteRecord.magicOff)
  let sameProp := vMagic == GOV_VOTE_MAGIC && decide (v.realm = p.realm) && v.proposalId == p.proposalId
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr voter) ∧ e.realm = p.realm ∧
  s.slot.toNat < p.votingEndSlot.toNat ∧ 0 < e.amount.toNat ∧
  (vMagic = 0 ∨ vMagic = GOV_VOTE_MAGIC) ∧ (sameProp = false ∨ v.voted = 0) ∧
  AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
  (SpanValid (dataPtr prop) GovProposal.size → SpanValid (dataPtr escrow) VoteEscrow.size →
    SpanValid (dataPtr voteRec) VoteRecord.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr escrow) VoteEscrow.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr prop) GovProposal.size →
    spansDisjoint (dataPtr escrow) VoteEscrow.size (dataPtr prop) GovProposal.size →
    (VoteRecord.read s' (dataPtr voteRec)).voted = 1 ∧
    (VoteEscrow.read s' (dataPtr escrow)).unlockSlot.toNat = max e.unlockSlot.toNat p.votingEndSlot.toNat ∧
    (VoteEscrow.read s' (dataPtr escrow)).amount = e.amount ∧
    (VoteEscrow.read s' (dataPtr escrow)).owner = e.owner ∧
    (GovProposal.read s' (dataPtr prop)).yesVotes.toNat = p.yesVotes.toNat + e.amount.toNat ∧
    WritesOnly s s' [(dataPtr voteRec, VoteRecord.size), (dataPtr escrow, VoteEscrow.size),
      (dataPtr prop, GovProposal.size)])
theorem gov_castVote_no_double_vote_and_locks_past_end (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCastVote input s = .ok () s') :
    CpiHandlerFree (handleCastVote input) ∧ ∃ n prop ix progId escrow voteRec voter,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok escrow s ∧
      nextCursor escrow s = .ok voteRec s ∧ nextCursor voteRec s = .ok voter s ∧
      VoteCast s s' prop escrow voteRec voter progId := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleCastVote checkRec checkSized checkPdaKey at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_7, hkey,
    hreq_13, hF₁.slotEq ▸ UInt64.lt_iff_toNat_lt.mp hreq_17, UInt64.lt_iff_toNat_lt.mp hreq_18, hreq_15,
    by simpa [VoteRecord.read, GovProposal.read] using hreq_16,
    atCanonicalPda hF₁ hHi hderivePda hreq_14, fun validProp validEscrow validRec _ _ _ => ?_⟩
  exact ⟨by svm_struct_update, (congrArg UInt64.toNat (by svm_struct_update)).trans (maxU64_toNat ..),
    by svm_struct_update, by svm_struct_update,
    (congrArg UInt64.toNat (by svm_struct_update)).trans (MathAuto.toNat_add_eq hadd), by close_writes_only hframe⟩
/-- What a successful `UnlockVoteCoins` checked in `s` before its only CPI. The last conjunct states the time
    separation from `CastVote`: once an escrow may exit, every proposal it voted on (`votingEnd ≤ unlockSlot`)
    is closed for voting (`CastVote` needs `nowSlot < votingEnd`). -/
abbrev Unlocked (s : SvmState) (realm escrow owner : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr owner) ∧
  e.realm = readPubkey s (keyPtr realm) ∧ e.unlockSlot.toNat ≤ s.slot.toNat ∧ 0 < amount.toNat ∧
  amount.toNat ≤ e.amount.toNat ∧ ∀ votingEnd : UInt64, votingEnd.toNat ≤ e.unlockSlot.toNat →
    ¬ s.slot.toNat < votingEnd.toNat
/-- Exit path of `UnlockVoteCoins`: the source is the vault pinned in the realm, the destination is a different,
    initialized token account of the realm mint chosen by the signing owner (its delegate and close authority
    are not inspected), and in `mid` (the state handed to the transfer) the escrow is debited by exactly
    `amount`, with `owner` and `unlockSlot` unchanged. The owner's signature and the time lock are the only
    conditions: no fee, no haircut, no pause flag and no quorum. -/
abbrev Exited (s mid : SvmState) (realm escrow ownerTok vault : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  let r := GovRealm.read s (dataPtr realm)
  r.escrowVault = readPubkey s (keyPtr vault) ∧ readPubkey s (keyPtr vault) ≠ readPubkey s (keyPtr ownerTok) ∧
  readPubkey s (dataPtr ownerTok) = r.mint ∧ s.readU8 (dataPtr ownerTok + 108) = 1 ∧
  (SpanValid (dataPtr escrow) VoteEscrow.size →
    (VoteEscrow.read mid (dataPtr escrow)).amount.toNat + amount.toNat = e.amount.toNat ∧
    (VoteEscrow.read mid (dataPtr escrow)).owner = e.owner ∧
    (VoteEscrow.read mid (dataPtr escrow)).unlockSlot = e.unlockSlot ∧
    WritesOnly s mid [(dataPtr escrow, VoteEscrow.size)])
theorem gov_unlock_owner_only_and_disjoint_from_voting (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleUnlockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow owner ownerTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok owner s ∧ nextCursor owner s = .ok ownerTok s ∧
      nextCursor ownerTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ unlockPrefix input s = .ok args mid ∧
      args.2.1 = vault ∧ args.2.2.2.1 = ownerTok ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      Unlocked s realm escrow owner (s.readU64 (ix.ptr + 1)) ∧
      Exited s mid realm escrow ownerTok vault (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold unlockPrefix checkRec checkUserSplAccount at pre
  svm_symexec pre
  subst hret
  have unlocked := UInt64.le_iff_toNat_le.mp hreq_15
  exact ⟨_, _, _, _, escrow, owner, ownerTok, mint, vault, _, mid, hparse, hcursor, hcursor_1,
    hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, rfl, ⟨hreq_7, hkey_1, hkey, unlocked,
      UInt64.lt_iff_toNat_lt.mp hreq_14, hsub, fun _ closed => Nat.not_lt.mpr (Nat.le_trans closed unlocked)⟩,
    hkey_3, hreq_9, hreq_12.trans hkey_2.symm, hreq_13, fun valid => ⟨((Nat.sub_eq_iff_eq_add hsub).mp
      ((congrArg UInt64.toNat (by svm_struct_update)).trans (MathAuto.toNat_sub_eq hsub)).symm).symm,
      by svm_struct_update, by svm_struct_update, by close_writes_only hframe⟩⟩
/-- What a successful `InitGovRealm` checked in `s` and pinned in `s'`: the mint has no freeze authority, the
    escrow vault is a token account of that mint with no delegate and no close authority, and its key is stored
    in the realm. -/
abbrev RealmPinned (s s' : SvmState) (realm mint vault : AccountView) : Prop :=
  s.readU32 (dataPtr mint + 46) = 0 ∧
  (AboveStack (dataPtr vault) 165 → AboveStack (keyPtr mint) 32 →
    readPubkey s (dataPtr vault) = readPubkey s (keyPtr mint) ∧ s.readU32 (dataPtr vault + 72) = 0 ∧
    s.readU32 (dataPtr vault + 129) = 0) ∧
  (SpanValid (dataPtr realm) GovRealm.size → WritesOnly s s' [(dataPtr realm, GovRealm.size)] ∧
    (spansDisjoint (dataPtr realm) GovRealm.size (keyPtr vault) 32 → AboveStack (keyPtr vault) 32 →
      (GovRealm.read s' (dataPtr realm)).escrowVault = readPubkey s (keyPtr vault)))
theorem gov_init_pins_unfreezable_single_vault (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitGovRealm input s = .ok () s') :
    ∃ n realm ix progId mint vault, parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      nextCursor realm s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ RealmPinned s s' realm mint vault := by
  unfold handleInitGovRealm checkRec checkSplMint checkSplAccount checkUserSplAccount at h
  svm_symexec h
  refine ⟨_, _, _, _, mint, vault, hparse, hcursor, hcursor_1, hreq_9, fun aboveVault aboveMint => ?_,
    fun valid => ⟨by close_writes_only hframe, fun apart aboveKey => ?_⟩⟩
  · rw [← input_pubkey_kept hF₁ hHi ⟨aboveVault.1, by omega⟩,
      ← input_pubkey_kept hF₁ hHi aboveMint, ← input_u32_kept hF₁ hHi aboveVault (off := 72) (by decide),
      ← input_u32_kept hF₁ hHi aboveVault (off := 129) (by decide)]
    exact ⟨hreq_13, hreq_16, hreq_17⟩
  · exact copied_key_at_entry valid (by decide) apart aboveKey hHi hframe (fun x w => by
      rcases w with (((((w | w) | w) | w) | w) | w) | w
      all_goals exact inSpan_of_field valid (by decide) w) hcopy_1
open LeanSVM.Verify.StructFrameAuto
/-- A successful `CreateProposal` requires the fresh proposal account to sign. -/
theorem createProposal_requires_prop_signer (input : Ptr) (s s' : SvmState)
    (h : handleCreateProposal input s = .ok () s') :
    ∃ n realm ix progId prop,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok prop s ∧
      s.readU8 (prop + ABI.accIsSignerOffset) ≠ 0 := by
  unfold handleCreateProposal checkRec checkSized at h
  simp only [bind_assoc] at h
  svm_symexec h 20
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, hparse, hcursor, hreq_7⟩
/-- A successful `CreateProposal` writes only the realm and the fresh proposal. -/
theorem gov_createProposal_writes_only_realm_and_proposal (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateProposal input s = .ok () s') :
    CpiHandlerFree (handleCreateProposal input) ∧ ∃ n realm ix progId prop,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok prop s ∧
      (SpanValid (dataPtr realm) GovRealm.size → SpanValid (dataPtr prop) GovProposal.size →
        WritesOnly s s' [(dataPtr realm, GovRealm.size), (dataPtr prop, GovProposal.size)]) := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleCreateProposal checkRec checkSized at h
  svm_symexec h
  exact ⟨_, _, _, _, prop, hparse, hcursor, fun validRealm validProp => by close_writes_only hframe⟩
/-- What a successful `LockVoteCoins` checked in `s` and credited in `mid` (the state handed to the transfer):
    the voter signed, the destination is the vault pinned in the realm, an existing escrow belongs to the voter,
    and the escrow grows by exactly `amount` while an existing lock slot and owner are unchanged. A fresh escrow
    (`magic = 0`) is stamped with the escrow magic, an open lock slot and the realm key, whatever its other bytes
    held. On both paths the owner recorded in `mid` is the signing voter's key. -/
abbrev Locked (s mid : SvmState) (realm escrow voter vault : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  let e' := VoteEscrow.read mid (dataPtr escrow)
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
  (e.magic = 0 → s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) ∧
  (GovRealm.read s (dataPtr realm)).escrowVault = readPubkey s (keyPtr vault) ∧ 0 < amount.toNat ∧
  (e.magic ≠ 0 → e.owner = readPubkey s (keyPtr voter)) ∧
  (SpanValid (dataPtr escrow) VoteEscrow.size →
    e'.amount.toNat = (if e.magic = 0 then 0 else e.amount.toNat) + amount.toNat ∧
    (e.magic ≠ 0 → e'.owner = e.owner ∧ e'.unlockSlot = e.unlockSlot) ∧
    (e.magic = 0 → e'.magic = GOV_ESCROW_MAGIC ∧ e'.unlockSlot = 0) ∧
    (spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr voter) 32 → AboveStack (keyPtr voter) 32 →
      VoteEscrow.get_owner (dataPtr escrow) mid = .ok (readPubkey s (keyPtr voter)) mid ∧
      e'.owner = readPubkey s (keyPtr voter)) ∧
    (e.magic = 0 → spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr realm) 32 →
      AboveStack (keyPtr realm) 32 → e'.realm = readPubkey s (keyPtr realm)) ∧
    WritesOnly s mid [(dataPtr escrow, VoteEscrow.size)])
local macro "spans" : tactic => `(tactic| grind [SymExec.WSpan, inSpan, SpanValid])
theorem gov_lock_credits_exact_amount (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleLockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow voter voterTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok voter s ∧ nextCursor voter s = .ok voterTok s ∧
      nextCursor voterTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ lockPrefix input s = .ok args mid ∧
      args.2.2.2.1 = vault ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      Locked s mid realm escrow voter vault (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount at pre
  svm_symexec +split pre
  all_goals
    subst hret
    refine ⟨_, _, _, _, escrow, voter, voterTok, mint, vault, _, mid, hparse, hcursor,
      hcursor_1, hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, hreq_7, by grind [VoteEscrow.read], hkey_1,
      UInt64.lt_iff_toNat_lt.mp hreq_12, by grind [VoteEscrow.read], fun valid => ?_⟩
  · rw [ite_eq_left (beq_iff_eq.mpr hc)] at hs₆
    have total : (VoteEscrow.read mid (dataPtr escrow)).amount = 0 + s.readU64 (ix.ptr + 1) := by
      svm_struct_update
    have tail : ∀ y, ¬ (SymExec.WSpan (dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.amountOff) 8 y) → mid.mem y = s₄.mem y := fun y out => by
      simp [hs₆, hs₅, SymExec.mem_writeU64_of_not_wspan, not_or.mp out]
    refine ⟨by grind [VoteEscrow.read], fun live => (live hc).elim, fun _ => ⟨by svm_struct_update,
      by svm_struct_update⟩, fun apart above => ?_, fun _ apart above => ?_, by close_writes_only hframe⟩
    · have owner := copied_key_then_kept valid (by decide) apart above hHi hframe (fun x w => by spans) hcopy_1
        tail fun y w => by spans
      exact ⟨(get_owner_reads ..).trans (congrArg (SvmStep.ok · mid) owner), owner⟩
    have sp : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₃.spLe (hs₂ ▸ Nat.le_trans hF₁.spLe hHi)
    exact copied_key_then_kept (W₂ := fun y => y.toNat < STACK_MEM_HI.toNat ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.ownerOff) 32 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.amountOff) 8 y) valid (by decide) apart above hHi hframe
      (fun x w => by spans) hcopy (fun y out => (tail y (by grind)).trans (hF₄.mem y (by grind))) fun y w => by spans
  · rw [ite_eq_right (mt beq_iff_eq.mp hc)] at hs₂
    have total : (VoteEscrow.read mid (dataPtr escrow)).amount =
        (VoteEscrow.read s (dataPtr escrow)).amount + s.readU64 (ix.ptr + 1) := by svm_struct_update
    have owned : (VoteEscrow.read mid (dataPtr escrow)).owner = (VoteEscrow.read s (dataPtr escrow)).owner := by
      svm_struct_update
    exact ⟨by grind [VoteEscrow.read], fun _ => ⟨owned, by svm_struct_update⟩, fun fresh => (hc fresh).elim,
      by grind [get_owner_reads, VoteEscrow.read], fun fresh => (hc fresh).elim, by close_writes_only hframe⟩
theorem gov_lock_fresh_escrow_requires_escrow_signer (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleLockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow voter voterTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok voter s ∧
      nextCursor voter s = .ok voterTok s ∧
      nextCursor voterTok s = .ok mint s ∧
      nextCursor mint s = .ok vault s ∧
      lockPrefix input s = .ok args mid ∧
      ((VoteEscrow.read s (dataPtr escrow)).magic = 0 →
        s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) := by
  obtain ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, args, mid, locked⟩ :=
    gov_lock_credits_exact_amount input s s' hLo hHi h
  exact ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, args, mid, by grind⟩
theorem gov_closeVoteEscrow_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteEscrow input s = .ok () s') :
    ∃ n escrow ix progId owner dest target pre,
      parseIxOnly input s = .ok (n, escrow, ix, progId) s ∧
      nextCursor escrow s = .ok owner s ∧
      nextCursor owner s = .ok dest s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteEscrow.read s (dataPtr escrow)).owner = readPubkey s (keyPtr owner) ∧
      (VoteEscrow.read s (dataPtr escrow)).amount = 0 ∧
      (VoteEscrow.read s (dataPtr escrow)).unlockSlot.toNat ≤ s.slot.toNat ∧
      DrainTargetChoice pre owner dest target 1 ∧
      (SpanValid (dataPtr escrow) VoteEscrow.size →
        (VoteEscrow.read pre (dataPtr escrow)).amount = 0 ∧
        (VoteEscrow.read pre (dataPtr escrow)).unlockSlot = 0) ∧
      drainClosedAccount escrow target pre = .ok () s' := by
  unfold handleCloseVoteEscrow checkRec resolveDrainDest at h
  svm_symexec +split h
  all_goals
    exact ⟨n, escrow, _, progId, owner, dest, _, s₃, hparse, hcursor, hcursor_1, hreq_5, hkey, hreq_6,
      UInt64.le_iff_toNat_le.mp hreq_7, by simp [DrainTargetChoice], fun valid => ⟨by svm_field_eq, by svm_field_eq⟩, h⟩
theorem gov_closeVoteRecord_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteRecord input s = .ok () s') :
    ∃ n voteRec ix progId prop voter dest target entry pre,
      parseIxOnly input s = .ok (n, voteRec, ix, progId) s ∧
      nextCursor voteRec s = .ok prop s ∧
      nextCursor prop s = .ok voter s ∧
      nextCursor voter s = .ok dest s ∧
      SymExec.SymFrame (fun _ => False) s entry ∧
      entry.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteRecord.read entry (dataPtr voteRec)).voter = readPubkey entry (keyPtr voter) ∧
      AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
      DrainTargetChoice pre voter dest target 2 ∧
      (((readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (((VoteRecord.read entry (dataPtr voteRec)).realm = (GovProposal.read entry (dataPtr prop)).realm ∧
            (VoteRecord.read entry (dataPtr voteRec)).proposalId =
              (GovProposal.read entry (dataPtr prop)).proposalId) →
          (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat ≤ entry.slot.toNat)) ∨
        (readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = DEAD_MAGIC) ∨
        (entry.readU64 (prop + ABI.accDataLenOffset) = 0 ∧
          entry.readU64 (prop + ABI.accLamportsOffset) = 0)) ∧
      (VoteRecord.read pre (dataPtr voteRec)).voted = 0 ∧
      drainClosedAccount voteRec target pre = .ok () s' := by
  unfold handleCloseVoteRecord checkRec checkPdaKey resolveDrainDest at h
  svm_symexec +split h
  all_goals
    exact ⟨_, _, _, _, prop, voter, dest, _, s₁, _, hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6,
      by simpa [VoteRecord.read] using hreq_7, atCanonicalPda hF₁ hHi hderivePda hreq_4, by simp [DrainTargetChoice],
      by grind [VoteRecord.read, GovProposal.read, UInt64.le_iff_toNat_le], by svm_struct_update, h⟩
theorem gov_closeProposal_drains_after_finalize_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseProposal input s = .ok () s') :
    ∃ n prop ix progId realm dest pre,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
      nextCursor prop s = .ok realm s ∧
      nextCursor realm s = .ok dest s ∧
      (GovProposal.read s (dataPtr prop)).realm = readPubkey s (keyPtr realm) ∧
      ((GovProposal.read s (dataPtr prop)).passed = 0 ∨
        (GovProposal.read s (dataPtr prop)).actionKind = 3) ∧
      (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
          (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat < 2 ^ 64 ∧
      (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
          (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat ≤ s.slot.toNat ∧
      drainClosedAccount prop dest pre = .ok () s' := by
  unfold handleCloseProposal finalizeEndSlot checkRec at h
  svm_symexec h
  exact ⟨n, prop, _, progId, realm, dest, _, hparse, hcursor, hcursor_1, hkey, hreq_8,
    by grind [GovProposal.read, GovRealm.read], by grind [GovProposal.read, GovRealm.read], h⟩
theorem gov_closeVoteRecord_later_slots_cannot_cast
    (inputClose inputCast : Ptr) (sClose sClose' sCast sCast' : SvmState)
    (hLoClose : 145 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoCast : 145 ≤ sCast.stackSp.toNat) (hHiCast : sCast.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseVoteRecord inputClose sClose = .ok () sClose')
    (cast : handleCastVote inputCast sCast = .ok () sCast') :
    ∃ nClose voteRecClose ixClose progIdClose propClose voterClose destClose entryClose
      nCast propCast ixCast progIdCast escrowCast voteRecCast voterCast,
      parseIxOnly inputClose sClose = .ok (nClose, voteRecClose, ixClose, progIdClose) sClose ∧
      nextCursor voteRecClose sClose = .ok propClose sClose ∧
      nextCursor propClose sClose = .ok voterClose sClose ∧
      nextCursor voterClose sClose = .ok destClose sClose ∧
      SymExec.SymFrame (fun _ => False) sClose entryClose ∧
      parseIxOnly inputCast sCast = .ok (nCast, propCast, ixCast, progIdCast) sCast ∧
      nextCursor propCast sCast = .ok escrowCast sCast ∧
      nextCursor escrowCast sCast = .ok voteRecCast sCast ∧
      nextCursor voteRecCast sCast = .ok voterCast sCast ∧
      (((readPubkey entryClose (ownerPtr propClose) = readPubkey entryClose progIdClose ∧
          entryClose.readU64 (propClose + ABI.accDataLenOffset) = GovProposal.size ∧
          entryClose.readU32 (dataPtr propClose + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).realm =
          (GovProposal.read entryClose (dataPtr propClose)).realm ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).proposalId =
          (GovProposal.read entryClose (dataPtr propClose)).proposalId) →
        sClose.slot.toNat ≤ sCast.slot.toNat →
        (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sCast (dataPtr propCast)).votingEndSlot →
        False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, -, -, -, -, hCloseInfo, -, -⟩ :=
    gov_closeVoteRecord_owner_signed_and_drains inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨-, _, _, _, _, _, _, _, hpCast, hh1, hh2, hh3, hCastInfo⟩ :=
    gov_castVote_no_double_vote_and_locks_past_end inputCast sCast sCast' hLoCast hHiCast cast
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, hpCast, hh1, hh2, hh3,
    by grind [hEntryClose.slotEq]⟩
theorem gov_closeProposal_later_slots_cannot_finalize
    (inputClose inputFin : Ptr) (sClose sClose' sFin sFin' : SvmState)
    (hLoClose : 41 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoFin : 41 ≤ sFin.stackSp.toNat) (hHiFin : sFin.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseProposal inputClose sClose = .ok () sClose')
    (fin : handleFinalizeProposal inputFin sFin = .ok () sFin') :
    ∃ nClose propClose ixClose progIdClose realmClose destClose
      nFin propFin ixFin progIdFin realmFin mintFin,
      parseIxOnly inputClose sClose = .ok (nClose, propClose, ixClose, progIdClose) sClose ∧
      nextCursor propClose sClose = .ok realmClose sClose ∧
      nextCursor realmClose sClose = .ok destClose sClose ∧
      parseIxOnly inputFin sFin = .ok (nFin, propFin, ixFin, progIdFin) sFin ∧
      nextCursor propFin sFin = .ok realmFin sFin ∧
      nextCursor realmFin sFin = .ok mintFin sFin ∧
      (sClose.slot.toNat ≤ sFin.slot.toNat →
        (GovProposal.read sClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sFin (dataPtr propFin)).votingEndSlot →
        (GovRealm.read sClose (dataPtr realmClose)).votingPeriodSlots =
          (GovRealm.read sFin (dataPtr realmFin)).votingPeriodSlots →
        False) := by
  have closed := gov_closeProposal_drains_after_finalize_window inputClose sClose sClose' hLoClose hHiClose close
  have final := gov_finalize_requires_strict_majority_and_window inputFin sFin sFin' hLoFin hHiFin fin
  grind
/-- Participation is risk-free. Compiled-handler facts, one conjunct per instruction:
    1. `InitGovRealm` needs a mint without freeze authority and a vault without delegate or close authority, and
       pins the vault key in the realm.
    2. `CreateProposal` is CPI-free and writes only the realm and the new proposal.
    3. `CastVote` is CPI-free, is signed by the escrow owner, keeps the escrow `amount` and `owner`, and moves
       its lock to exactly `max(unlockSlot, votingEndSlot)`.
    4. `FinalizeProposal` is CPI-free and writes only the proposal.
    5. `LockVoteCoins` is voter-signed, pays into the pinned vault, and credits the escrow by the exact amount,
       leaving an existing `owner` and `unlockSlot` unchanged. On a fresh and on an existing escrow alike,
       `VoteEscrow.get_owner` then returns the signing voter's key.
    6. `UnlockVoteCoins` needs only the escrow owner's signature and `nowSlot ≥ unlockSlot`, pays out of the pinned
       vault into a different initialized token account of the realm mint that the owner names (delegated and
       closeable accounts included), and debits the escrow by the exact amount.
    By `WritesOnly.escrow_kept`, every escrow record outside the listed writes keeps all its fields, so no
    instruction reduces another voter's `amount`, changes an `owner`, or moves another escrow's `unlockSlot`:
    the only write to `unlockSlot` of an existing escrow is the owner-signed `CastVote`. -/
theorem gov_participation_risk_free :
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleInitGovRealm input s = .ok () s' → ∃ n realm ix progId mint vault,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok mint s ∧
        nextCursor mint s = .ok vault s ∧ RealmPinned s s' realm mint vault) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCreateProposal input s = .ok () s' → CpiHandlerFree (handleCreateProposal input) ∧
        ∃ n realm ix progId prop, parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
        nextCursor realm s = .ok prop s ∧ (SpanValid (dataPtr realm) GovRealm.size →
          SpanValid (dataPtr prop) GovProposal.size →
          WritesOnly s s' [(dataPtr realm, GovRealm.size), (dataPtr prop, GovProposal.size)])) ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCastVote input s = .ok () s' → CpiHandlerFree (handleCastVote input) ∧
        ∃ n prop ix progId escrow voteRec voter, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok escrow s ∧ nextCursor escrow s = .ok voteRec s ∧
        nextCursor voteRec s = .ok voter s ∧ VoteCast s s' prop escrow voteRec voter progId) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleFinalizeProposal input s = .ok () s' → CpiHandlerFree (handleFinalizeProposal input) ∧
        ∃ n prop ix progId realm mint, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok realm s ∧ nextCursor realm s = .ok mint s ∧ Finalized s s' prop realm mint) ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleLockVoteCoins input s = .ok () s' → ∃ n realm ix progId escrow voter voterTok mint vault args mid,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
        nextCursor escrow s = .ok voter s ∧ nextCursor voter s = .ok voterTok s ∧
        nextCursor voterTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
        lockPrefix input s = .ok args mid ∧ args.2.2.2.1 = vault ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
        Locked s mid realm escrow voter vault (s.readU64 (ix.ptr + 1))) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleUnlockVoteCoins input s = .ok () s' → ∃ n realm ix progId escrow owner ownerTok mint vault args mid,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
        nextCursor escrow s = .ok owner s ∧ nextCursor owner s = .ok ownerTok s ∧
        nextCursor ownerTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
        unlockPrefix input s = .ok args mid ∧ args.2.1 = vault ∧ args.2.2.2.1 = ownerTok ∧
        args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧ Unlocked s realm escrow owner (s.readU64 (ix.ptr + 1)) ∧
        Exited s mid realm escrow ownerTok vault (s.readU64 (ix.ptr + 1))) :=
  ⟨gov_init_pins_unfreezable_single_vault, gov_createProposal_writes_only_realm_and_proposal,
    gov_castVote_no_double_vote_and_locks_past_end, gov_finalize_requires_strict_majority_and_window,
    gov_lock_credits_exact_amount, gov_unlock_owner_only_and_disjoint_from_voting⟩
/-- The governance program has no mint authority and no treasury: realm setup, proposal creation, voting and
    finalization are CPI-free, and the only CPI of `LockVoteCoins`/`UnlockVoteCoins` is the SDK's SPL
    `TransferChecked` (never `MintTo`), reached after a CPI-free prefix. `AllocVoteRecord` invokes only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
theorem gov_no_mint_authority_or_treasury (input : Ptr) :
    CpiHandlerFree (handleInitGovRealm input) ∧ CpiHandlerFree (handleCreateProposal input) ∧
    CpiHandlerFree (handleCastVote input) ∧ CpiHandlerFree (handleFinalizeProposal input) ∧
    CpiHandlerFree (lockPrefix input) ∧ CpiHandlerFree (unlockPrefix input) ∧
    handleLockVoteCoins input = (lockPrefix input >>= fun a =>
      tokenTransferChecked a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    handleUnlockVoteCoins input = (unlockPrefix input >>= fun a =>
      tokenTransferCheckedSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
        TAG_GOV_ESCROW a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2) :=
  ⟨by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, rfl, rfl⟩
/-- The escrow vault check is the destination check plus exactly three requirements: the token owner is the
    escrow authority, there is no delegate and there is no close authority. `UnlockVoteCoins` runs only the
    first line on the voter's destination, so a delegated or closeable token account is a valid exit. -/
theorem gov_unlock_destination_only_adds_vault_checks (tok tokProg : AccountView) (mintKey ownerKey : Ptr) :
    checkSplAccount tok tokProg mintKey ownerKey = (do
      checkUserSplAccount tok tokProg mintKey
      SolanaM.require (← pubkeyEq (dataPtr tok + 32) ownerKey) GErr.vaultMismatch
      SolanaM.require ((← loadU32 (dataPtr tok) 72) == 0) GErr.vaultMismatch
      SolanaM.require ((← loadU32 (dataPtr tok) 129) == 0) GErr.vaultMismatch) :=
  rfl
/-- `AllocVoteRecord` (op 6) checks the canonical vote record address and invokes only the System program.
    The prefix is CPI-free, pins `sysProg` to the all-zero System program key, requires `voteRec` at the canonical
    address of `["govr", proposalKey, voterKey]` and writes no account data (`Allocated`). The rest of the
    instruction is `allocTail`: SDK `Transfer`, `Allocate` and `Assign` calls, and every invocation in the CPI
    trace names `sysProg.key`. No token-program call exists on this path, so it cannot mint or move coins, and by
    `WritesOnly.escrow_kept` no `GovRealm` or `VoteEscrow` byte is written by the program. -/
theorem gov_allocVoteRecord_system_only_and_canonical_pda (input : Ptr) (s s' : SvmState)
    (hLo : 616 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleAllocVoteRecord input s = .ok () s') :
    CpiHandlerFree (allocVotePrefix input) ∧
    handleAllocVoteRecord input = (allocVotePrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 VoteRecord.size a.2.2.2.2.1 a.2.2.2.2.2) ∧
    ∃ n payer ix progId voteRec sysProg args mid, parseIxOnly input s = .ok (n, payer, ix, progId) s ∧
      nextCursor payer s = .ok voteRec s ∧ nextCursor voteRec s = .ok sysProg s ∧
      allocVotePrefix input s = .ok args mid ∧ args.2.1 = voteRec ∧ args.2.2.1 = sysProg ∧
      Allocated s mid s' voteRec sysProg progId TAG_GOV_VOTE (ix.ptr + 9) (ix.ptr + 41) 32 := by
  refine ⟨by cpi_free, rfl, ?_⟩
  obtain ⟨args, mid, pre, tail⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold allocVotePrefix at pre
  svm_symexec pre
  obtain ⟨buf, u, alloc, ⟨⟩⟩ := (bind_ok_iff ..).mp pre
  exact ⟨_, _, _, _, _, _, _, _, hparse, hcursor, hcursor_1, run, rfl, rfl, allocated hLo hHi alloc tail⟩
/-- `story_theorem name := a ∧ b ∧ c` states and proves the conjunction of the listed theorems under one name. -/
syntax (docComment)? "story_theorem " ident " := " sepBy1(ident, " ∧ ") : command
macro_rules
  | `($[$doc:docComment]? story_theorem $name := $[$parts]∧*) => do
    let ty ← parts.pop.foldrM (fun part ty => `(type_of% @$part ∧ $ty)) (← `(type_of% @$(parts.back!)))
    `($[$doc]? theorem $name : $ty := ⟨$[@$parts],*⟩)
/-- User story: a voter cannot lose tokens. No instruction reduces or redirects another voter's escrow
    (`gov_participation_risk_free`, including the fresh-escrow owner readback of `Locked`), the single unfreezable
    vault covers every escrow at once (`gov_escrow_solvency_trace`), the exit destination needs no delegate or
    close-authority condition (`gov_unlock_destination_only_adds_vault_checks`), the program holds no mint
    authority or treasury (`gov_no_mint_authority_or_treasury`), and record allocation calls only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
story_theorem story_gov_voter_cannot_lose_tokens := gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  gov_unlock_destination_only_adds_vault_checks ∧ gov_no_mint_authority_or_treasury ∧
  gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: no vote counts twice. A vote needs the unused record at the one canonical address of
    `(proposal, voter)` and marks it, one key tuple has one canonical address, and allocating that record only
    calls the System program, which cannot reset a program-owned record. -/
story_theorem story_gov_no_vote_counts_twice := gov_castVote_no_double_vote_and_locks_past_end ∧
  canonicalPda_unique ∧ gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: a proposal passes only with a strict coin majority, and time cannot be gamed. Finalization needs
    `2 * yes > max(snapshot, live)` inside the voting window, a vote locks its coins past the window end, and an
    escrow can exit only once every proposal it voted on is closed for voting. -/
story_theorem story_gov_majority_and_no_time_attack := gov_finalize_requires_strict_majority_and_window ∧
  strictMajority_iff ∧ gov_castVote_no_double_vote_and_locks_past_end ∧
  gov_unlock_owner_only_and_disjoint_from_voting
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
