/-
  Percolator.Verify.PromiseCoreWindDownFwd
  Forward existence (G3) of three compiled Core cranks, over ANY chain and `LocalTxSetup`. Every premise is a
  fact about the account database, the instruction bytes, the meta list or the signer list.
  * `op14_startWindDown_constructive`: an active market whose oracle is stale (`lastOracleSlot + maxStaleness <
    slot`) accepts `StartWindDown` with an EMPTY signer list. Compiled `Core.dispatch` returns `.ok`, the
    transaction is a `ProgramAgaveStep`, and the committed market differs only in `status = STATUS_WINDDOWN`.
  * `op19_closeAccount_constructive`: a flat portfolio with zero capital and zero margin totals, signed by its
    stored owner, accepts `CloseAccount` to a distinct writable recipient. `Core.dispatch` returns `.ok`, the
    transaction is a `ProgramAgaveStep`, the committed portfolio holds zero lamports and the recipient the sum.
    The handler also zeroes the data and writes the `MAGIC_CLOSED` tombstone. That readback is not restated here.
    The owner-as-recipient form (duplicate marker) is out of scope: `LocalTxSetup` requires distinct keys.
  * `op16_resolveMarket_constructive` (namespace `PromiseCoreWindDownOpsFwd`): a wind-down market whose open
    interest, raw basis and active-leg count are all zero accepts `ResolveMarket` with an EMPTY signer list.
    Compiled `Core.dispatch` returns `.ok` (`ExitStep.run`), the transaction is a `ProgramAgaveStep` writing only
    the market (`ExitStep`), and the committed market is `resolved before`: `status = STATUS_RESOLVED`, the payout
    ratio frozen at `min realizedPool totalPosPnl / totalPosPnl`, `insFronted = 0`, every other field unchanged.
    It REQUIRES `totalPosPnl ≠ 0` (some winner PnL is still unclaimed). With `totalPosPnl = 0` the handler also
    runs the dust and orphan sweep of `sweepResolvedDust`. That branch is NOT proved here.
  * `startWindDown_witness`, `closeAccount_witness`, `resolveMarket_witness`: the three theorems instantiated on
    a concrete `witChain` each, real successful runs.
  `Op 10`, `Op 13`, `Op 17` (`PromiseCoreCranksFwd`) and the crank chain are NOT proved in this file.
-/
import Percolator.Verify.AbstractSimpleSpecs
import LeanSVM.Verify.ConstructiveExitAuto
import LeanSVM.Verify.WitnessAuto
namespace Percolator.Verify.PromiseCoreWindDownCranksFwd

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto TxCommitFrame Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition

local notation "dp₀" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `Core.dispatch` on a serialized transaction is the route table at the first instruction byte. -/
theorem dispatch_route (S : LocalTxSetup c metas signers ix pid) (len : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO S.slots.sPre = route (byteArrayRead ix 0) ACC_MEM_LO S.slots.sPre := by
  have byte := S.ixByte 0 len
  rw [u64_add_0] at byte
  rw [dispatch_eq_route (fwd_parseIxOnly S.slots).run (S.ixLen ▸ len), byte]
  rfl

/-- Op 14 accounts: the market, writable. No signer is listed. -/
def windDownMetas (mktKey : Pubkey) : List TxAccMeta := [⟨mktKey, true⟩]

/-- The market record after Op 14: only `status` changed, to wind-down. -/
structure WoundDown (m m' : Market) : Prop where
  eq : m' = { m with status := STATUS_WINDDOWN }

section Op14

variable {mktKey : Pubkey} {a : ChainAcct}

local notation "M₁" => windDownMetas mktKey

/-- **Op 14, forward.** On any chain where the market is active and its oracle is stale, compiled
`Core.dispatch` succeeds on a `StartWindDown` transaction with an empty signer list, the transaction is a
`ProgramAgaveStep`, and the committed market record differs only in `status = STATUS_WINDDOWN`. -/
theorem op14_startWindDown_constructive {P : AgavePolicy} (S : LocalTxSetup c M₁ [] ix pid)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) (ha : c.accts mktKey = some a)
    (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
      c.slot.toNat) :
    ∃ t a', Core.dispatch ACC_MEM_LO (serializeTx c M₁ [] ix pid) = .ok () t ∧
      P.Step pid Core.dispatch c (commitTx c M₁ [] t) [] ∧ (commitTx c M₁ [] t).accts mktKey = some a' ∧
      Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN } := by
  have f := S.facts 0 Nat.one_pos
  have acct : S.slots.acct ⟨0, Nat.one_pos⟩ = a := acct_of_lookup ha
  have sz : (S.slots.acct ⟨0, Nat.one_pos⟩).data.size = Market.size.toNat := acct ▸ hs
  have wr := f.writable_ne (S.metaWritable ⟨0, Nat.one_pos⟩ rfl)
  have own := f.owned (acct ▸ ho)
  have len := f.dataLen.trans (by rw [sz, UInt64.ofNat_toNat])
  have rd := (f.readStruct (svm_codec Market) (Nat.le_of_eq sz.symm)).trans
    (congrArg Market.readBytes (congrArg ChainAcct.data acct))
  have mg : S.slots.sPre.readU32 (dp₀ S) = MAGIC_MARKET := (congrArg Market.magic rd).trans hm
  have st := beq_iff_eq.mpr ((congrArg Market.status rd).trans active)
  have span := f.spanValid (w := Market.size) (Nat.le_of_eq sz.symm)
  obtain ⟨r, t, lib, hr, -⟩ := TxForward.fwd_getClockSlot S.slots.sPre (S.room (by decide))
    (show STACK_MEM_HI.toNat % 8 = 0 by decide)
  have cert : TxExecState (fun _ => False) Core.Kernels.getClockSlot S.slots.sPre r t :=
    ⟨(AbstractVaultSpecs.kernel_getClock_iff ..).mpr lib.run, lib.mem, lib.spGe, lib.slotEq, lib.clockUnixTs,
      lib.clockEpoch⟩
  have mem := cert.mem
  have clk : TxExecution (fun _ => False) Core.Kernels.getClockSlot S.slots.sPre (fun r t => r = S.slots.sPre.slot ∧
      t.readU64 ((dp₀ S) + Market.lastOracleSlotOff) = (Market.readBytes a.data).lastOracleSlot ∧
      t.readU64 ((dp₀ S) + Market.maxStalenessOff) = (Market.readBytes a.data).maxStaleness ∧
      Market.read t (dp₀ S) = Market.readBytes a.data) :=
    ⟨r, t, cert, hr, (by svm_acc_read : _ = S.slots.sPre.readU64 _).trans (congrArg Market.lastOracleSlot rd),
      (by svm_acc_read : _ = S.slots.sPre.readU64 _).trans (congrArg Market.maxStaleness rd),
      (by svm_acc_read : _ = Market.read S.slots.sPre _).trans rd⟩
  have le : (Market.readBytes a.data).lastOracleSlot ≤ c.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have age : decide ((if S.slots.sPre.slot ≥ (Market.readBytes a.data).lastOracleSlot
      then S.slots.sPre.slot - (Market.readBytes a.data).lastOracleSlot else 0) >
      (Market.readBytes a.data).maxStaleness) = true := by
    change decide ((if c.slot ≥ _ then c.slot - _ else 0) > _) = true
    rw [ite_eq_left le]
    exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_sub_of_le _ _ le ▸ by omega))
  have hp := TxForward.fwd_unpack1 S.slots PErr.aliasedAccounts (Nat.le_refl 1) (fun _ _ => rfl)
  have exec : TxExecution (dirtyData S.slots [⟨0, Nat.one_pos⟩]) (Core.SimpleOps.handleStartWindDown ACC_MEM_LO)
      S.slots.sPre (fun _ t => WoundDown (Market.readBytes a.data) (Market.read t (dp₀ S))) := by
    svm_chain_fwd S using [hp, clk]
    have keep := ‹Market.read _ (dp₀ S) = Market.readBytes a.data›
    exact ⟨((Market.read_after_set_status _ _ _ _ span rfl).1).trans
      (congrArg (fun m => { m with status := STATUS_WINDDOWN }) keep)⟩
  obtain ⟨⟨⟩, t, cert, post⟩ := exec
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans cert.run
  have p := constructive_local_step (P := P) S (fun _ h => nomatch h) run cert.mem (by svm_slots_writable)
  obtain ⟨a', found, read⟩ := p.readStruct (S.metaWritable ⟨0, Nat.one_pos⟩ rfl) mktKey (svm_codec Market)
    (Nat.le_of_eq sz.symm)
  exact ⟨t, a', run, p.step, found, read.trans post.eq⟩

end Op14

/-- Op 19 accounts: the portfolio (writable), its owner (signer), a distinct rent recipient (writable). -/
def closeMetas (pfl owner dest : Pubkey) : List TxAccMeta := [⟨pfl, true⟩, ⟨owner, false⟩, ⟨dest, true⟩]

section Op19

open Percolator.Core.Kernels

variable {pfl owner dest : Pubkey} {a : ChainAcct}

local notation "M₃" => closeMetas pfl owner dest
local macro "slot!" : term => `(by simp [closeMetas])

/-- **Op 19, forward.** On any chain holding a flat, emptied portfolio whose owner signs, compiled
`Core.dispatch` succeeds on a `CloseAccount` transaction, the transaction is a `ProgramAgaveStep`, and the
commit closes the portfolio: its lamports are zero and the recipient holds the exact sum. -/
theorem op19_closeAccount_constructive {P : AgavePolicy} (S : LocalTxSetup c M₃ [owner] ix pid)
    (signed : P.Signed [owner]) (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.closeAccount)
    (ha : c.accts pfl = some a) (ho : a.owner = pid) (hs : a.data.size = PflOff.size.toNat)
    (hm : (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO)
    (hown : (PortfolioHeader.readBytes a.data).owner = owner)
    (cap : (PortfolioHeader.readBytes a.data).capital = 0)
    (locked : (PortfolioHeader.readBytes a.data).totalLockedMm = 0)
    (mm : (PortfolioHeader.readBytes a.data).totalMm = 0) (im : (PortfolioHeader.readBytes a.data).totalIm = 0)
    (flat : ∀ j < 8, (portfolioLayout.readSlotBytes a.data j).active = 0 ∧
      (portfolioLayout.readSlotBytes a.data j).side = SIDE_FLAT)
    (lam : a.lamports.toNat + (c.acctOrEmpty dest).lamports.toNat < 2 ^ 64) :
    ∃ t src dst, Core.dispatch ACC_MEM_LO (serializeTx c M₃ [owner] ix pid) = .ok () t ∧
      P.Step pid Core.dispatch c (commitTx c M₃ [owner] t) [owner] ∧
      (commitTx c M₃ [owner] t).accts pfl = some src ∧ (commitTx c M₃ [owner] t).accts dest = some dst ∧
      src.lamports = 0 ∧ dst.lamports.toNat = a.lamports.toNat + (c.acctOrEmpty dest).lamports.toNat := by
  have f₀ := S.facts 0 slot!
  have f₁ := S.facts 1 slot!
  have f₂ := S.facts 2 slot!
  have acct : S.slots.acct ⟨0, slot!⟩ = a := acct_of_lookup ha
  have sz : (S.slots.acct ⟨0, slot!⟩).data.size = PflOff.size.toNat := acct ▸ hs
  have mk₀ : (S.slots.sPre.readU8 (S.slots.slotPtr 0) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₀.marker
  have mk₁ : (S.slots.sPre.readU8 (S.slots.slotPtr 1) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₁.marker
  have mk₂ : (S.slots.sPre.readU8 (S.slots.slotPtr 2) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₂.marker
  have sg := f₁.signer_ne (List.mem_singleton_self _)
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₂ := f₂.writable_ne (S.metaWritable ⟨2, slot!⟩ rfl)
  have own := f₀.owned (acct ▸ ho)
  have len : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == PflOff.size) = true :=
    beq_iff_eq.mpr (f₀.dataLen.trans (by rw [sz, UInt64.ofNat_toNat]))
  have kne : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 2)) := fun h =>
    S.key_ne (i := ⟨0, slot!⟩) (j := ⟨2, slot!⟩) (Fin.ne_of_val_ne (Nat.zero_ne_add_one 1))
      ((f₀.key.symm.trans h).trans f₂.key)
  have rd := (f₀.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq sz.symm))).trans
    (congrArg PortfolioHeader.readBytes (congrArg ChainAcct.data acct))
  have mg : (S.slots.sPre.readU32 ((dp₀ S) + PortfolioHeader.magicOff) == MAGIC_PORTFOLIO) = true :=
    beq_iff_eq.mpr ((congrArg PortfolioHeader.magic rd).trans hm)
  have ow : readPubkey S.slots.sPre ((dp₀ S) + PortfolioHeader.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) :=
    (congrArg PortfolioHeader.owner rd).trans (hown.trans f₁.key.symm)
  have zz : (S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.capitalOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalLockedMmOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalMmOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalImOff) == 0) = true := by
    rw [show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.capital rd).trans cap,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalLockedMm rd).trans locked,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalMm rd).trans mm,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalIm rd).trans im]
    rfl
  have slots := (portfolioLayout.readBytes_pre S.slots (i := ⟨0, slot!⟩) rfl (Nat.le_of_eq sz.symm)).2.1
  have loop : TxExecState (fun _ => False) (checkAllLegsFlatLoop (dp₀ S) 0) S.slots.sPre () S.slots.sPre :=
    fwd_of_eq (Specs.checkAllLegsFlatLoop_succeeds _ 0 _ fun j _ h8 => by
      have e := slots j.toNat h8
      rw [UInt64.ofNat_toNat, acct] at e
      exact (show _ = Leg.read _ (legPtrAt _ j) from e) ▸ flat j.toNat h8)
  have hp := TxForward.fwd_parse3 S.slots (Nat.le_refl 3)
  have exec : ∃ t, Core.SimpleOps.handleCloseAccount ACC_MEM_LO S.slots.sPre = .ok () t := by
    have g₀ := f₀.field (off := PortfolioHeader.magicOff) (w := 4) (Nat.le_trans (by decide) (Nat.le_of_eq sz.symm))
    obtain ⟨⟨⟩, z, cert, -⟩ := fwd_zeroWords (dp₀ S) 0 (PflOff.size >>> 3) S.slots.sPre
      (f₀.spanValid (w := PflOff.size) (Nat.le_of_eq sz.symm)).2
    have frame : MemStackOr S.slots.sPre (z.writeU32 ((dp₀ S) + PortfolioHeader.magicOff) MAGIC_CLOSED)
        (dirtyData S.slots [⟨0, slot!⟩]) :=
      (cert.mem.weaken fun x hx => S.dataFootprint (i := ⟨0, slot!⟩) List.mem_cons_self (Nat.le_of_eq sz.symm) x
        (u64_add_0 _ ▸ hx)).trans_same ((WireAuto.CpiBufAuto.memStackOr_writeU32 MAGIC_CLOSED g₀.2.1).weaken fun x hx =>
        S.dataFootprint (i := ⟨0, slot!⟩) List.mem_cons_self (w := 4)
        (Nat.le_trans (by decide) (Nat.le_of_eq sz.symm)) x
          (u64_add_0 _ ▸ hx))
    have hdr (i : Fin (closeMetas pfl owner dest).length) : SpanValid (S.slots.slotPtr i.val) 88 :=
      AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup i)
    have rdl (i : Fin (closeMetas pfl owner dest).length) := ((S.slots.hdr_unchanged_of_inDirtyDataSlots frame
      (S.nonDup i)).readU64 (hdr i) (off := ABI.accLamportsOffset) (by decide)).symm.trans
      (S.facts i.val i.isLt).lamports
    have l₀ := ((hdr ⟨0, slot!⟩).field_noWrap (off := ABI.accLamportsOffset) (w := 8) (by decide)).2.1
    have l₂ := ((hdr ⟨2, slot!⟩).field_noWrap (off := ABI.accLamportsOffset) (w := 8) (by decide)).2.1
    have zero : TxExecution (fun _ => True) (CPI.zeroWords (dp₀ S) 0 (PflOff.size >>> 3)) S.slots.sPre (fun _ t =>
        ((t.writeU32 ((dp₀ S) + PortfolioHeader.magicOff) MAGIC_CLOSED).readU64
          (S.slots.slotPtr 2 + ABI.accLamportsOffset)).toNat +
        ((t.writeU32 ((dp₀ S) + PortfolioHeader.magicOff) MAGIC_CLOSED).readU64
          (S.slots.slotPtr 0 + ABI.accLamportsOffset)).toNat < 2 ^ 64) := by
      refine ⟨(), z, cert.weaken fun _ _ => trivial, ?_⟩
      show UInt64.toNat _ + UInt64.toNat _ < _
      rw [rdl ⟨2, slot!⟩, rdl ⟨0, slot!⟩, acct, S.acct_eq ⟨2, slot!⟩ dest]
      omega
    svm_chain_fwd S using [hp, loop, zero]
  obtain ⟨t, handler⟩ := exec
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans handler
  obtain ⟨_, -, -, ⟨src, dst, hsrc, hdst, zero, sum⟩, -⟩ := AbstractSimpleSpecs.handleCloseAccount_spec S.bounds handler
  exact ⟨t, src, dst, run, AgaveConstructiveStep.target_of_ok S.slots signed run, hsrc, hdst, zero,
    sum.trans (congrArg (·.lamports.toNat + _) (acctOrEmpty_of_lookup ha))⟩

end Op19

/-! ## Non-vacuity: one concrete chain on which both cranks run -/

/-- A program-owned active market: magic `MKTP`, every other byte zero. -/
def witMkt : ChainAcct := ⟨⟨5, 6, 7, 8⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x4D, 0x4B, 0x54, 0x50] ++ Array.replicate 460 0⟩, false⟩

/-- A program-owned flat, empty portfolio: magic `PFLO`, every other byte zero (owner is the zero key). -/
def witPfl : ChainAcct := ⟨⟨9, 9, 9, 9⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x50, 0x46, 0x4C, 0x4F] ++ Array.replicate 972 0⟩, false⟩

/-- The two accounts at slot `1`. The market's oracle slot and staleness bound are both `0`. -/
def witChain : Chain := WitnessAuto.mkChain 1 [witMkt, witPfl]

/-- Witness kit shared by the Core forward files: the permissive policy (every key may sign, none is a PDA),
    the key `n`, and `n` zero bytes with the listed single-byte fields set. -/
def witPolicy : AgavePolicy := ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩
def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def wb (n : Nat) (sets : List (Nat × UInt8)) : ByteArray :=
  ⟨sets.foldl (fun a p => a.setIfInBounds p.1 p.2) (Array.replicate n 0)⟩

/-- `op14_startWindDown_constructive` applies to `witChain`: the crank is a real successful run. -/
theorem startWindDown_witness : ∃ t, Core.dispatch ACC_MEM_LO
    (serializeTx witChain (windDownMetas witMkt.key) [] ⟨#[14]⟩ witMkt.owner) = .ok () t := by
  obtain ⟨t, _, run, -⟩ := op14_startWindDown_constructive (P := witPolicy) (c := witChain) (mktKey := witMkt.key)
    (ix := ⟨#[14]⟩) (pid := witMkt.owner) (a := witMkt) ⟨by decide +kernel, by decide, by decide, by decide⟩
    ⟨by decide, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  exact ⟨t, run⟩

/-- `witPfl` is a flat, empty portfolio owned by the zero key. -/
theorem witPfl_flat : witPfl.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes witPfl.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes witPfl.data).owner = ⟨0, 0, 0, 0⟩ ∧
    (PortfolioHeader.readBytes witPfl.data).capital = 0 ∧ (PortfolioHeader.readBytes witPfl.data).totalLockedMm = 0 ∧
    (PortfolioHeader.readBytes witPfl.data).totalMm = 0 ∧ (PortfolioHeader.readBytes witPfl.data).totalIm = 0 ∧
    ∀ j < 8, (portfolioLayout.readSlotBytes witPfl.data j).active = 0 ∧
      (portfolioLayout.readSlotBytes witPfl.data j).side = SIDE_FLAT := by decide +kernel

/-- `op19_closeAccount_constructive` applies to `witChain` with the zero key signing. -/
theorem closeAccount_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx witChain
    (closeMetas witPfl.key ⟨0, 0, 0, 0⟩ ⟨7, 7, 7, 7⟩) [⟨0, 0, 0, 0⟩] ⟨#[19]⟩ witPfl.owner) = .ok () t := by
  obtain ⟨size, magic, owner, cap, locked, mm, im, flat⟩ := witPfl_flat
  obtain ⟨t, _, _, run, -⟩ := op19_closeAccount_constructive (P := witPolicy) (c := witChain) (pfl := witPfl.key)
    (owner := ⟨0, 0, 0, 0⟩) (dest := ⟨7, 7, 7, 7⟩) (ix := ⟨#[19]⟩) (pid := witPfl.owner) (a := witPfl)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (fun _ _ => ⟨trivial, id⟩) ⟨by decide, rfl⟩
    rfl rfl size magic owner cap locked mm im flat (by decide +kernel)
  exact ⟨t, run⟩

end Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ## Op 16 `ResolveMarket` -/
namespace Percolator.Verify.PromiseCoreWindDownOpsFwd

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto ConstructiveExitAuto TxCommitFrame
open Percolator Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open PromiseCoreWindDownCranksFwd (dispatch_route witPolicy)

variable {c : Chain} {ix : ByteArray} {pid : Pubkey}

/-- No-wrap address facts of a field inside a valid span, and inclusion of its bytes in the span. -/
theorem fieldIn {m sz : UInt64} (v : SpanValid m sz) (off w : UInt64) (fit : off.toNat + w.toNat ≤ sz.toNat) :
    ((m + off).toNat = m.toNat + off.toNat ∧ (m + off).toNat + w.toNat ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (m + off).toNat) ∧ ∀ x, inSpan (m + off) w x → inSpan m sz x :=
  ⟨v.field_noWrap fit, fun _ => v.inSpan_sub fit⟩

/-- The market record after Op 16: resolved, with the payout ratio frozen and fronted debt cancelled. -/
def resolved (b : Market) : Market :=
  { b with status := STATUS_RESOLVED, insFronted := 0, resolvedDen := b.totalPosPnl
           resolvedNum := if b.realizedPool < b.totalPosPnl then b.realizedPool else b.totalPosPnl }

attribute [local irreducible] SvmState.readU64 SvmState.readU8 SvmState.readU32 SvmState.writeU64
  SvmState.writeU8 in
/-- The write tail of Op 16 on any state with a valid market span and unclaimed winner PnL. The memory
    accessors are irreducible here so that `svm_fwd` settles the guard read after the four writes by frames. -/
theorem resolve_tail (d m : Ptr) (s : SvmState) (v : SpanValid m Market.size)
    (pnl : ¬ (s.readU64 (m + Market.totalPosPnlOff) == 0) = true) :
    TxExecution (inSpan m Market.size) (do
      let rPool ← Market.get_realizedPool m
      let totPnl ← Market.get_totalPosPnl m
      Market.set_resolvedNum m (if rPool < totPnl then rPool else totPnl)
      Market.set_resolvedDen m totPnl
      Market.set_status m STATUS_RESOLVED
      Market.set_insFronted m 0
      Core.Kernels.sweepResolvedDust d m) s (fun _ t => Market.read t m = resolved (Market.read s m)) := by
  suffices h : ∃ W, TxExecution W _ s _ ∧ ∀ x, W x → inSpan m Market.size x from
    let ⟨_, ⟨r, t, cert, post⟩, sub⟩ := h
    ⟨r, t, cert.weaken sub, post⟩
  obtain ⟨q1, k1⟩ := fieldIn v Market.resolvedNumOff 8 (by decide)
  obtain ⟨q2, k2⟩ := fieldIn v Market.resolvedDenOff 8 (by decide)
  obtain ⟨q3, k3⟩ := fieldIn v Market.statusOff 1 (by decide)
  obtain ⟨q4, k4⟩ := fieldIn v Market.insFrontedOff 8 (by decide)
  obtain ⟨q5, -⟩ := fieldIn v Market.totalPosPnlOff 8 (by decide)
  constructor
  constructor
  svm_fwd
  · show Market.read _ m = _
    unfold resolved
    svm_struct_update
  · intro x hx
    simp only [false_or, or_false] at hx
    exact hx.elim (k1 x) fun hx => hx.elim (k2 x) fun hx => hx.elim (k3 x) (k4 x)

/-- Op 16 accounts: the DEX and the market, both writable. No signer is listed. -/
def resolveMetas (dex mkt : Pubkey) : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩]

section Op16
variable {dex mkt : Pubkey} {d m : ChainAcct}
local notation "M₂" => resolveMetas dex mkt
local macro "slot!" : term => `(by simp [resolveMetas])
local notation "dd" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
local notation "md" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)

/-- **Op 16, forward.** On any chain holding a program-owned DEX and a wind-down market linked to it, with
    zero open interest, raw basis and active legs on both sides and `totalPosPnl ≠ 0`, compiled `Core.dispatch`
    succeeds on a `ResolveMarket` transaction with an empty signer list. The step commits only the market,
    whose record becomes `resolved before`. There is no oracle, clock or authority premise. -/
theorem op16_resolveMarket_constructive {P : AgavePolicy} (S : LocalTxSetup c M₂ [] ix pid)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket)
    (hd : c.accts dex = some d) (hdo : d.owner = pid) (hds : d.data.size = Dex.size.toNat)
    (hdm : byteArrayReadU32 d.data 0 = MAGIC_DEX)
    (hm : c.accts mkt = some m) (hmo : m.owner = pid) (hms : m.data.size = Market.size.toNat)
    (hmm : byteArrayReadU32 m.data 0 = MAGIC_MARKET)
    (link : (Market.readBytes m.data).dex = dex)
    (wd : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (z1 : (Market.readBytes m.data).oiLong = 0) (z2 : (Market.readBytes m.data).oiShort = 0)
    (z3 : (Market.readBytes m.data).rawBasisLong = 0) (z4 : (Market.readBytes m.data).rawBasisShort = 0)
    (z5 : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0) :
    ∃ t m', ExitStep P pid Core.dispatch S [⟨1, slot!⟩] t ∧ (commitTx c M₂ [] t).accts mkt = some m' ∧
      Market.readBytes m'.data = resolved (Market.readBytes m.data) := by
  have f₀ := S.facts 0 slot!
  have f₁ := S.facts 1 slot!
  have a₀ : S.slots.acct ⟨0, slot!⟩ = d := acct_of_lookup hd
  have a₁ : S.slots.acct ⟨1, slot!⟩ = m := acct_of_lookup hm
  have s₀ : (S.slots.acct ⟨0, slot!⟩).data.size = Dex.size.toNat := a₀ ▸ hds
  have s₁ : (S.slots.acct ⟨1, slot!⟩).data.size = Market.size.toNat := a₁ ▸ hms
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₁ := f₁.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)
  have o₀ := f₀.owned (a₀ ▸ hdo)
  have o₁ := f₁.owned (a₁ ▸ hmo)
  have l₀ := f₀.dataLen.trans (by rw [s₀, UInt64.ofNat_toNat])
  have l₁ := f₁.dataLen.trans (by rw [s₁, UInt64.ofNat_toNat])
  have rd := (f₁.readStruct (svm_codec Market) (Nat.le_of_eq s₁.symm)).trans
    (congrArg Market.readBytes (congrArg ChainAcct.data a₁))
  have g₀ : S.slots.sPre.readU32 (dd S) = MAGIC_DEX := by
    have h := f₀.readU32 0 (Nat.le_trans (by decide) (Nat.le_of_eq s₀.symm))
    rw [u64_add_0, a₀] at h
    exact h.trans hdm
  have g₁ : S.slots.sPre.readU32 (md S) = MAGIC_MARKET := by
    rw [← u64_add_0 (md S)]
    exact (congrArg Market.magic rd).trans hmm
  have lk : readPubkey S.slots.sPre ((md S) + Market.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) :=
    (congrArg Market.dex rd).trans (link.trans f₀.key.symm)
  have st := beq_iff_eq.mpr ((congrArg Market.status rd).trans wd)
  have zz : (S.slots.sPre.readU64 ((md S) + Market.oiLongOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.oiShortOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.rawBasisLongOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.rawBasisShortOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.activeLegsOff) == 0) = true := by
    rw [show S.slots.sPre.readU64 _ = _ from (congrArg Market.oiLong rd).trans z1,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.oiShort rd).trans z2,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.rawBasisLong rd).trans z3,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.rawBasisShort rd).trans z4,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.activeLegs rd).trans z5]
    rfl
  have tp : ¬ (S.slots.sPre.readU64 ((md S) + Market.totalPosPnlOff) == 0) = true :=
    fun h => pnl ((congrArg Market.totalPosPnl rd).symm.trans (beq_iff_eq.mp h))
  have hp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts (Nat.le_refl 2) (fun _ _ => rfl)
  have tail := resolve_tail (dd S) (md S) S.slots.sPre (f₁.spanValid (Nat.le_of_eq s₁.symm)) tp
  have exec : TxExecution (dirtyData S.slots [⟨1, slot!⟩]) (Core.SimpleOps.handleResolveMarket ACC_MEM_LO)
      S.slots.sPre (fun _ t => Market.read t (md S) = resolved (Market.read S.slots.sPre (md S))) := by
    clear rd
    unfold Core.SimpleOps.handleResolveMarket
    svm_chain_fwd S using [hp, tail]
  obtain ⟨⟨⟩, t, cert, post⟩ := exec
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans cert.run
  have p : ExitStep P pid Core.dispatch S [⟨1, slot!⟩] t :=
    ⟨constructive_local_step S (fun _ h => nomatch h) run cert.mem (by svm_slots_writable), run⟩
  obtain ⟨m', found, read⟩ := p.readStruct (S.metaWritable ⟨1, slot!⟩ rfl) mkt (svm_codec Market)
    (Nat.le_of_eq s₁.symm)
  exact ⟨t, m', p, found, read.trans (post.trans (congrArg resolved rd))⟩

end Op16

/-! ## Non-vacuity: one concrete chain on which the crank runs -/

/-- A program-owned DEX under the zero key: magic `PDEX`, every other byte zero. -/
def witDex : ChainAcct := ⟨⟨0, 0, 0, 0⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 132 0⟩, false⟩

/-- A drained wind-down market of `witDex`: magic `MKTP`, `status = 1`, `totalPosPnl = 1`, all else zero. -/
def witMkt : ChainAcct := ⟨⟨5, 6, 7, 8⟩, ⟨1, 2, 3, 4⟩, 1,
  ⟨#[0x4D, 0x4B, 0x54, 0x50, 1] ++ Array.replicate 187 0 ++ #[1] ++ Array.replicate 271 0⟩, false⟩

/-- The two accounts at slot `1`. -/
def witChain : Chain := WitnessAuto.mkChain 1 [witDex, witMkt]

/-- `witMkt` meets every market premise of `op16_resolveMarket_constructive`. -/
theorem witMkt_drained : witMkt.data.size = Market.size.toNat ∧ byteArrayReadU32 witMkt.data 0 = MAGIC_MARKET ∧
    (Market.readBytes witMkt.data).dex = witDex.key ∧ (Market.readBytes witMkt.data).status = STATUS_WINDDOWN ∧
    (Market.readBytes witMkt.data).oiLong = 0 ∧ (Market.readBytes witMkt.data).oiShort = 0 ∧
    (Market.readBytes witMkt.data).rawBasisLong = 0 ∧ (Market.readBytes witMkt.data).rawBasisShort = 0 ∧
    (Market.readBytes witMkt.data).activeLegs = 0 ∧ (Market.readBytes witMkt.data).totalPosPnl ≠ 0 := by
  decide +kernel

/-- `op16_resolveMarket_constructive` applies to `witChain`: the crank is a real successful run that commits
    `status = STATUS_RESOLVED` with the payout ratio `0 / 1` (the pool is empty). -/
theorem resolveMarket_witness : ∃ t m', Core.dispatch ACC_MEM_LO
    (serializeTx witChain (resolveMetas witDex.key witMkt.key) [] ⟨#[16]⟩ witMkt.owner) = .ok () t ∧
    (commitTx witChain (resolveMetas witDex.key witMkt.key) [] t).accts witMkt.key = some m' ∧
    (Market.readBytes m'.data).status = STATUS_RESOLVED ∧ (Market.readBytes m'.data).resolvedDen = 1 := by
  obtain ⟨size, magic, link, wd, z1, z2, z3, z4, z5, pnl⟩ := witMkt_drained
  obtain ⟨t, m', p, found, read⟩ := op16_resolveMarket_constructive (P := witPolicy) (c := witChain)
    (dex := witDex.key) (mkt := witMkt.key) (ix := ⟨#[16]⟩) (pid := witMkt.owner) (d := witDex) (m := witMkt)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ ⟨by decide, rfl⟩ rfl rfl
    (by decide +kernel) (by decide +kernel) rfl rfl size magic link wd z1 z2 z3
    z4 z5 pnl
  exact ⟨t, m', p.run, found, read ▸ rfl, read ▸ by decide +kernel⟩

end Percolator.Verify.PromiseCoreWindDownOpsFwd
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespaces ["Percolator.Verify.PromiseCoreWindDownCranksFwd.",
    "Percolator.Verify.PromiseCoreWindDownOpsFwd."]
