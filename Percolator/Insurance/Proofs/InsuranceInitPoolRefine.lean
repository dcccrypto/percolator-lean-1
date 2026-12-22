import LeanSVM.Verify.ConstructiveChainAutoCore
import LeanSVM.Verify.Hygiene
import Percolator.InsuranceModule
import Percolator.Insurance.Proofs.InsuranceDslEq

/-!
# Percolator.Insurance.Proofs.InsuranceInitPoolRefine

`handleInitPool` (guard/CPI prefix followed by the `Query.Update` `initPoolUpdate`) runs
exactly like the byte-level body `initPoolSteps` whenever the four bound key regions do not
overlap the pool data.
-/

set_option linter.unusedSimpArgs false

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule

/-- Byte `i` of the little-endian encoding used by `SvmState.writeU64`. -/
def wordByte (s : SvmState) (v : UInt64) (i : UInt64) : UInt8 := (s.writeU64 0 v).mem i

theorem mem_writeU64_at (s t : SvmState) (q v a : UInt64) :
    (s.writeU64 q v).mem a = if (a - q).toNat < 8 then wordByte t v (a - q) else s.mem a := by
  obtain ⟨d, rfl⟩ : ∃ d, a = q + d := ⟨a - q, by rw [UInt64.add_comm, UInt64.sub_add_cancel]⟩
  have hd : q + d - q = d := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  rw [hd]
  have hq : ∀ k : UInt64, (q + d == q + k) = (d == k) := by
    intro k
    by_cases h : d = k
    · simp [h]
    · have : q + d ≠ q + k := fun e => h ((UInt64.add_right_inj q).mp e)
      rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]
  have h0 : (q + d == q) = (d == 0) := by simpa using hq 0
  have assoc : ∀ x y : UInt64, q + x + y = q + (x + y) := fun x y => UInt64.add_assoc q x y
  simp only [wordByte, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    assoc, hq, h0, UInt64.zero_add]
  by_cases h : d.toNat < 8
  · rw [ite_eq_left h]
    obtain ⟨n, hn, rfl⟩ : ∃ n < 8, d = UInt64.ofNat n :=
      ⟨d.toNat, h, (UInt64.ofNat_toNat).symm⟩
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  · rw [ite_eq_right h]
    have ne : ∀ k : UInt64, k.toNat < 8 → (d == k) = false := by
      intro k hk
      have : d ≠ k := fun e => h (e ▸ hk)
      simpa using this
    simp (discharger := decide) only [ne]
    rfl

/-- Byte-level body of `InitPool`: guards, CPIs, `zeroWords`, field stores, key copies, log. -/
def initPoolSteps (input : Ptr) : SolanaM Unit := do
  let (pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId) ← parseStrict7 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 18) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  checkSystemProg sysProg
  SolanaM.require (!(← AccountView.isSigner pool)) PErr.invalidParams

  let bump          ← loadU8  ix.ptr 1
  let cooldownSlots ← loadU64 ix.ptr 2
  let rentLamports  ← loadU64 ix.ptr 10
  let withdrawDelaySlots ← if ix.len >= 26 then loadU64 ix.ptr 18 else pure 0
  let poolKind ← if ix.len >= 27 then loadU8 ix.ptr 26 else pure 0
  SolanaM.require (poolKind <= 1) PErr.invalidParams
  SolanaM.require (cooldownSlots <= MAX_COOLDOWN_SLOTS) PErr.invalidParams
  SolanaM.require (withdrawDelaySlots <= MAX_WITHDRAW_DELAY_SLOTS) PErr.invalidParams
  SolanaM.require (rentLamports >= 2_060_160) PErr.invalidParams

  -- Require `pool` is an uncreated System-owned 0-byte PDA (blocks re-init & dirty-buffer attacks
  -- while staying 100% immune to 1-lamport pre-funding griefing on real clusters!).
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.dataLen pool) == 0) Err.accountAlreadyInitialized

  -- Verify genuine Core `Market` & `Dex` owned by `percProg` and `mkt.insuranceAuth == pool.key`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  -- Bind the exact Core `Market` instance (Issue #54 #5): a re-created market at this pubkey differs.
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (AccountView.keyPtr dex)) IErr.dexMismatch
  SolanaM.require (← pubkeyEq (mData + poolAuthOff poolKind)
    (AccountView.keyPtr pool)) IErr.authMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) >= DexOff.size) Err.invalidAccountData
  let dData := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (dData + DexOff.quoteMint) (AccountView.keyPtr quoteMint)) IErr.mintMismatch

  -- Create `pool` PDA on-chain via SystemProgram Transfer + PDA-signed Allocate + Assign!
  -- Combined with `!(isSigner pool)`, Agave runtime enforces exact off-curve PDA derivation
  -- `["ins_pool", mkt.key, cooldownSlots_le, bump]`, making hand-rolled `sysSha256` redundant.
  let curLam ← AccountView.lamports pool
  if curLam < rentLamports then
    systemTransfer sysProg payer pool (rentLamports - curLam)
  systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt) (ix.ptr + 2)
    withdrawDelaySlots bump (poolTag poolKind)
  systemAssignInsPoolSigned   sysProg pool progId (AccountView.keyPtr mkt) (ix.ptr + 2)
    withdrawDelaySlots bump (poolTag poolKind)

  let pData := AccountView.dataPtr pool
  zeroWords pData 0 (InsPoolOff.size >>> 3)
  storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
  storeU8  pData InsPoolOff.bump bump
  storeU8  pData InsPoolOff.poolKind poolKind
  storeU64 pData InsPoolOff.cooldownSlots cooldownSlots
  storeU64 pData InsPoolOff.totalShares 0
  storeU64 pData InsPoolOff.withdrawDelaySlots withdrawDelaySlots
  storeU64 pData InsPoolOff.marketId marketId
  pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr percProg)
  pubkeyCopy (pData + InsPoolOff.dex)            (AccountView.keyPtr dex)
  pubkeyCopy (pData + InsPoolOff.market)         (AccountView.keyPtr mkt)
  pubkeyCopy (pData + InsPoolOff.quoteMint)      (AccountView.keyPtr quoteMint)
  log64 EVT_INS_INIT cooldownSlots bump.toUInt64 withdrawDelaySlots 0

/-- The write tail of `initPoolSteps`. -/
def initPoolTail (pData percK dexK mktK mintK : Ptr) (g : InitPoolVals) : SolanaM Unit := do
  zeroWords pData 0 (InsPoolOff.size >>> 3)
  storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
  storeU8  pData InsPoolOff.bump g.bump
  storeU8  pData InsPoolOff.poolKind g.kind
  storeU64 pData InsPoolOff.cooldownSlots g.cooldown
  storeU64 pData InsPoolOff.totalShares 0
  storeU64 pData InsPoolOff.withdrawDelaySlots g.delay
  storeU64 pData InsPoolOff.marketId g.marketId
  pubkeyCopy (pData + InsPoolOff.percolatorProg) percK
  pubkeyCopy (pData + InsPoolOff.dex)            dexK
  pubkeyCopy (pData + InsPoolOff.market)         mktK
  pubkeyCopy (pData + InsPoolOff.quoteMint)      mintK
  log64 EVT_INS_INIT g.cooldown g.bump.toUInt64 g.delay 0

/-- The 32 bytes at `k` lie outside the 168-byte pool record at `d`. -/
def KeySep (k d : Ptr) : Prop := ∀ i : UInt64, i.toNat < 32 → 168 ≤ (k + i - d).toNat

theorem zeroWords_step (p o n : UInt64) (h : (n == 0) = false) :
    zeroWords p o n = (storeU64 p o 0 >>= fun _ => zeroWords p (o + 8) (n - 1)) := by
  rw [CPI.zeroWords]
  simp [h]

theorem zeroWords_done (p o : UInt64) : zeroWords p o 0 = Pure.pure () := by
  rw [CPI.zeroWords]
  rfl

theorem mem_writeU32_at (s t : SvmState) (q : UInt64) (v : UInt32) (a : UInt64) :
    (s.writeU32 q v).mem a = if (a - q).toNat < 4 then (t.writeU32 0 v).mem (a - q) else s.mem a := by
  obtain ⟨d, rfl⟩ : ∃ d, a = q + d := ⟨a - q, by rw [UInt64.add_comm, UInt64.sub_add_cancel]⟩
  have hd : q + d - q = d := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  rw [hd]
  have hq : ∀ k : UInt64, (q + d == q + k) = (d == k) := by
    intro k
    by_cases h : d = k
    · simp [h]
    · have : q + d ≠ q + k := fun e => h ((UInt64.add_right_inj q).mp e)
      rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]
  have h0 : (q + d == q) = (d == 0) := by simpa using hq 0
  have assoc : ∀ x y : UInt64, q + x + y = q + (x + y) := fun x y => UInt64.add_assoc q x y
  simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, assoc, hq, h0, UInt64.zero_add]
  by_cases h : d.toNat < 4
  · rw [ite_eq_left h]
    obtain ⟨n, hn, rfl⟩ : ∃ n < 4, d = UInt64.ofNat n := ⟨d.toNat, h, (UInt64.ofNat_toNat).symm⟩
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    all_goals rfl
  · rw [ite_eq_right h]
    have ne : ∀ k : UInt64, k.toNat < 4 → (d == k) = false := by
      intro k hk
      have : d ≠ k := fun e => h (e ▸ hk)
      simpa using this
    simp (discharger := decide) only [ne]
    rfl

theorem mem_writeU8_at (s : SvmState) (q : UInt64) (v : UInt8) (a : UInt64) :
    (s.writeU8 q v).mem a = if a = q then v else s.mem a := by
  simp only [SvmState.writeU8, beq_iff_eq]

/-- Writing a field inside the record leaves every byte outside it alone. -/
theorem sub_field (d o a : UInt64) (n : Nat) (ho : o.toNat + n ≤ 168) (ha : 168 ≤ (a - d).toNat) :
    n ≤ (a - (d + o)).toNat := by
  have e : a - (d + o) = (a - d) - o := by
    grind
  have le : o ≤ a - d := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [e, UInt64.toNat_sub_of_le _ _ le]
  omega

theorem mem_field64 (s : SvmState) (d o v a : UInt64) (ho : o.toNat + 8 ≤ 168) (ha : 168 ≤ (a - d).toNat) :
    (s.writeU64 (d + o) v).mem a = s.mem a := by
  have := sub_field d o a 8 ho ha
  rw [mem_writeU64_at s s, ite_eq_right (by omega)]

theorem mem_field32 (s : SvmState) (d o a : UInt64) (v : UInt32) (ho : o.toNat + 4 ≤ 168)
    (ha : 168 ≤ (a - d).toNat) : (s.writeU32 (d + o) v).mem a = s.mem a := by
  have := sub_field d o a 4 ho ha
  rw [mem_writeU32_at s s, ite_eq_right (by omega)]

theorem mem_field8 (s : SvmState) (d o a : UInt64) (v : UInt8) (ho : o.toNat + 1 ≤ 168)
    (ha : 168 ≤ (a - d).toNat) : (s.writeU8 (d + o) v).mem a = s.mem a := by
  have := sub_field d o a 1 ho ha
  have ne : a ≠ d + o := by
    intro e
    rw [e, UInt64.sub_self] at this
    simp at this
  rw [mem_writeU8_at, ite_eq_right ne]

theorem readU64_of_mem (s t : SvmState) (x : UInt64) (h : ∀ i : UInt64, i.toNat < 8 → t.mem (x + i) = s.mem (x + i)) :
    t.readU64 x = s.readU64 x := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero] at h0
  have assoc : ∀ y z : UInt64, x + y + z = x + (y + z) := fun y z => UInt64.add_assoc x y z
  simp only [SvmState.readU64, SvmState.readU32, assoc, UInt64.reduceAdd, h0, h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- The 8 bytes at `x` lie outside the pool record at `d`. -/
def Outside (d x : UInt64) : Prop := ∀ i : UInt64, i.toNat < 8 → 168 ≤ (x + i - d).toNat

theorem read_field64 (s : SvmState) (d o v x : UInt64) (ho : o.toNat + 8 ≤ 168) (hx : Outside d x) :
    (s.writeU64 (d + o) v).readU64 x = s.readU64 x :=
  readU64_of_mem _ _ _ fun i hi => mem_field64 _ _ _ _ _ ho (hx i hi)

theorem read_field32 (s : SvmState) (d o x : UInt64) (v : UInt32) (ho : o.toNat + 4 ≤ 168) (hx : Outside d x) :
    (s.writeU32 (d + o) v).readU64 x = s.readU64 x :=
  readU64_of_mem _ _ _ fun i hi => mem_field32 _ _ _ _ _ ho (hx i hi)

theorem read_field8 (s : SvmState) (d o x : UInt64) (v : UInt8) (ho : o.toNat + 1 ≤ 168) (hx : Outside d x) :
    (s.writeU8 (d + o) v).readU64 x = s.readU64 x :=
  readU64_of_mem _ _ _ fun i hi => mem_field8 _ _ _ _ _ ho (hx i hi)

theorem KeySep.outside {k d : UInt64} (h : KeySep k d) (o : UInt64) (ho : o.toNat ≤ 24) :
    Outside d (k + o) := by
  intro i hi
  have e : k + o + i = k + (o + i) := UInt64.add_assoc k o i
  rw [e]
  exact h _ (by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega)

theorem KeySep.outside0 {k d : UInt64} (h : KeySep k d) : Outside d k := by
  have := h.outside 0 (by decide)
  rwa [UInt64.add_zero] at this

/-- `t` differs from `s` only in memory. -/
def MemOnly (s t : SvmState) : Prop := t = { s with mem := t.mem }

theorem MemOnly.refl (s : SvmState) : MemOnly s s := rfl

theorem MemOnly.w64 {s t : SvmState} (h : MemOnly s t) (a : UInt64) (v : UInt64) : MemOnly s (t.writeU64 a v) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = { s with mem := m } := ⟨_, h⟩
  rfl

theorem MemOnly.w32 {s t : SvmState} (h : MemOnly s t) (a : UInt64) (v : UInt32) : MemOnly s (t.writeU32 a v) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = { s with mem := m } := ⟨_, h⟩
  rfl

theorem MemOnly.w8 {s t : SvmState} (h : MemOnly s t) (a : UInt64) (v : UInt8) : MemOnly s (t.writeU8 a v) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = { s with mem := m } := ⟨_, h⟩
  rfl

theorem ok_logs_eq (s L R : SvmState) (l : List String) (hL : MemOnly s L) (hR : MemOnly s R) (h : L.mem = R.mem) :
    (SvmStep.ok () { L with logs := L.logs ++ l } : SvmStep Unit) = SvmStep.ok () { R with logs := R.logs ++ l } := by
  have e : L = R := by
    rw [hL, hR, h]
  rw [e]

theorem word_hit (r c : UInt64) (hr : r.toNat < 8) (hc : c.toNat % 8 = 0) : (r + c).toNat < 8 ↔ c = 0 := by
  have := c.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), ← UInt64.toNat_inj]
  have z : (0 : UInt64).toNat = 0 := rfl
  omega

theorem hit64 (t s : SvmState) (v D r x o : UInt64) (hr : r.toNat < 8) (hm : (x - o).toNat % 8 = 0) :
    (t.writeU64 (D + o) v).mem (D + (x + r)) = if x = o then wordByte s v r else t.mem (D + (x + r)) := by
  have e : D + (x + r) - (D + o) = r + (x - o) := by grind
  rw [mem_writeU64_at t s, e]
  simp only [word_hit r _ hr hm]
  by_cases h : x = o
  · rw [ite_eq_left (by grind), ite_eq_left h, h, UInt64.sub_self, UInt64.add_zero]
  · rw [ite_eq_right (by grind), ite_eq_right h]

theorem hit64z (t s : SvmState) (v D r x : UInt64) (hr : r.toNat < 8) (hm : x.toNat % 8 = 0) :
    (t.writeU64 D v).mem (D + (x + r)) = if x = 0 then wordByte s v r else t.mem (D + (x + r)) := by
  have := hit64 t s v D r x 0 hr (by rwa [UInt64.sub_zero])
  rwa [UInt64.add_zero] at this

/-- Byte 4 of the packed `InsPool` header word is the bump. -/
private theorem byte4 (m : UInt32) (b k : UInt8) :
    ((m.toUInt64 ||| b.toUInt64 <<< 32 ||| k.toUInt64 <<< 40) >>> 32).toUInt32.toUInt16.toUInt8 = b := by
  apply UInt8.toBitVec_inj.mp
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]

/-- Byte 5 is the pool kind. -/
private theorem byte5 (m : UInt32) (b k : UInt8) :
    (((m.toUInt64 ||| b.toUInt64 <<< 32 ||| k.toUInt64 <<< 40) >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = k := by
  apply UInt8.toBitVec_inj.mp
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]

/-- The low half is the magic. -/
private theorem lo32 (m : UInt32) (b k : UInt8) :
    (m.toUInt64 ||| b.toUInt64 <<< 32 ||| k.toUInt64 <<< 40).toUInt32 = m := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi]

/-- Bytes 6 and 7 are zero. -/
private theorem byte6 (m : UInt32) (b k : UInt8) :
    (((m.toUInt64 ||| b.toUInt64 <<< 32 ||| k.toUInt64 <<< 40) >>> 32).toUInt32 >>> 16).toUInt16 = 0 := by
  apply UInt16.toBitVec_inj.mp
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
      i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]

set_option maxHeartbeats 1000000 in
theorem initPool_tail_eq (p : LeanSVM.Verify.Query.Cursor InitPos) (g : InitPoolVals) (s : SvmState)
    (hLen : p.ix.len >= 18)
    (hCore : KeySep (AccountView.keyPtr (p.slot .core)) (AccountView.dataPtr (p.slot .pool)))
    (hDex : KeySep (AccountView.keyPtr (p.slot .dex)) (AccountView.dataPtr (p.slot .pool)))
    (hMkt : KeySep (AccountView.keyPtr (p.slot .mkt)) (AccountView.dataPtr (p.slot .pool)))
    (hMint : KeySep (AccountView.keyPtr (p.slot .mint)) (AccountView.dataPtr (p.slot .pool))) :
    (initPoolUpdate g).run (Pure.pure 0) p s =
      initPoolTail (AccountView.dataPtr (p.slot .pool)) (AccountView.keyPtr (p.slot .core))
        (AccountView.keyPtr (p.slot .dex)) (AccountView.keyPtr (p.slot .mkt))
        (AccountView.keyPtr (p.slot .mint)) g s := by
  simp only [LeanSVM.Verify.Query.Update.run, initPoolUpdate, initPoolTail, initPoolWrites, putKey, readKey,
    LeanSVM.Verify.loadPubkeyAt, LeanSVM.Writes.put, LeanSVM.Writes.nil, LeanSVM.Verify.Query.Event.emit,
    pubkeyCopy, InsPoolOff.size, InsPoolOff.magic, InsPoolOff.bump, InsPoolOff.poolKind,
    InsPoolOff.cooldownSlots, InsPoolOff.totalShares, InsPoolOff.withdrawDelaySlots, InsPoolOff.marketId,
    InsPoolOff.percolatorProg, InsPoolOff.dex, InsPoolOff.market, InsPoolOff.quoteMint,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, hLen, decide_true, ↓reduceIte]
  have h21 : (168 : UInt64) >>> 3 = 21 := by decide
  rw [h21]
  simp (discharger := decide) only [zeroWords_step]
  simp only [UInt64.reduceAdd, UInt64.reduceSub, zeroWords_done]
  simp only [LeanSVM.Verify.Query.bind, LeanSVM.Verify.Query.pure, LeanSVM.Verify.Query.Scalar.run,
    LeanSVM.wordStores, loadU64, rawLoadU64, storeU64, rawStoreU64, storeU32, rawStoreU32, storeU8,
    rawStoreU8, log64, sysLog64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, UInt64.add_zero,
    UInt64.zero_add, UInt64.reduceAdd]
  have c0 := hCore.outside0
  have c8 := hCore.outside 8 (by decide)
  have c16 := hCore.outside 16 (by decide)
  have c24 := hCore.outside 24 (by decide)
  have d0 := hDex.outside0
  have d8 := hDex.outside 8 (by decide)
  have d16 := hDex.outside 16 (by decide)
  have d24 := hDex.outside 24 (by decide)
  have m0 := hMkt.outside0
  have m8 := hMkt.outside 8 (by decide)
  have m16 := hMkt.outside 16 (by decide)
  have m24 := hMkt.outside 24 (by decide)
  have q0 := hMint.outside0
  have q8 := hMint.outside 8 (by decide)
  have q16 := hMint.outside 16 (by decide)
  have q24 := hMint.outside 24 (by decide)
  have z32 : ∀ (t : SvmState) (x : UInt64) (v : UInt32), Outside (p.slot .pool).dataPtr x →
      (t.writeU32 (p.slot .pool).dataPtr v).readU64 x = t.readU64 x := by
    intro t x v hx
    have := read_field32 t (p.slot .pool).dataPtr 0 x v (by decide) hx
    rwa [UInt64.add_zero] at this
  have z64 : ∀ (t : SvmState) (x v : UInt64), Outside (p.slot .pool).dataPtr x →
      (t.writeU64 (p.slot .pool).dataPtr v).readU64 x = t.readU64 x := by
    intro t x v hx
    have := read_field64 t (p.slot .pool).dataPtr 0 v x (by decide) hx
    rwa [UInt64.add_zero] at this
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  simp (discharger := first | assumption | decide) only [read_field64, read_field32, read_field8, z32, z64]
  refine ok_logs_eq s _ _ _ ?_ ?_ ?_
  · with_reducible repeat first | apply MemOnly.w64 | apply MemOnly.w32 | apply MemOnly.w8 | exact MemOnly.refl s
  · with_reducible repeat first | apply MemOnly.w64 | apply MemOnly.w32 | apply MemOnly.w8 | exact MemOnly.refl s
  funext a
  generalize (p.slot .pool).dataPtr = D
  by_cases hin : (a - D).toNat < 168
  · obtain ⟨w, r, hw, hr, rfl⟩ : ∃ (w : Nat) (r : UInt64), w < 21 ∧ r.toNat < 8 ∧
        a = D + (UInt64.ofNat (8 * w) + r) := by
      refine ⟨(a - D).toNat / 8, UInt64.ofNat ((a - D).toNat % 8), by omega, ?_, ?_⟩
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [← UInt64.ofNat_add, Nat.div_add_mod, UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]
    have hw' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨
        w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 ∨ w = 19 ∨ w = 20 := by omega
    rcases hw' with rfl | hw'
    · have h64 := fun (t : SvmState) (v x o : UInt64) => hit64 t s v D r x o hr
      have h64z := fun (t : SvmState) (v x : UInt64) => hit64z t s v D r x hr
      have h32 : ∀ (t : SvmState) (v : UInt32), (t.writeU32 D v).mem (D + (0 + r)) =
          if r.toNat < 4 then (s.writeU32 0 v).mem r else t.mem (D + (0 + r)) := by
        intro t v
        have e : D + (0 + r) - D = r := by grind
        rw [mem_writeU32_at t s, e]
      have h8 : ∀ (t : SvmState) (o : UInt64) (v : UInt8), (t.writeU8 (D + o) v).mem (D + (0 + r)) =
          if r = o then v else t.mem (D + (0 + r)) := by
        intro t o v
        have e : (D + (0 + r) = D + o) = (r = o) := by
          rw [UInt64.zero_add]
          exact propext (UInt64.add_right_inj D)
        rw [mem_writeU8_at]
        simp only [e]
      simp (config := { decide := true }) only [Nat.reduceMul, UInt64.reduceOfNat, h64, h64z, h32, h8,
        UInt64.reduceSub, UInt64.reduceToNat, Nat.reduceMod, ↓reduceIte]
      obtain ⟨n, hn, rfl⟩ : ∃ n < 8, r = UInt64.ofNat n := ⟨r.toNat, hr, (UInt64.ofNat_toNat).symm⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (config := { decide := true }) only [UInt64.reduceOfNat, UInt64.reduceToNat, ↓reduceIte]
      · exact congrArg (fun x : UInt32 => x.toUInt16.toUInt8) (lo32 (MAGIC_INS_POOL) g.bump g.kind)
      · exact congrArg (fun x : UInt32 => (x.toUInt16 >>> 8).toUInt8) (lo32 (MAGIC_INS_POOL) g.bump g.kind)
      · exact congrArg (fun x : UInt32 => (x >>> 16).toUInt16.toUInt8) (lo32 (MAGIC_INS_POOL) g.bump g.kind)
      · exact congrArg (fun x : UInt32 => ((x >>> 16).toUInt16 >>> 8).toUInt8) (lo32 (MAGIC_INS_POOL) g.bump g.kind)
      · exact byte4 (MAGIC_INS_POOL) g.bump g.kind
      · exact byte5 (MAGIC_INS_POOL) g.bump g.kind
      · exact congrArg (fun x : UInt16 => x.toUInt8) (byte6 (MAGIC_INS_POOL) g.bump g.kind)
      · exact congrArg (fun x : UInt16 => (x >>> 8).toUInt8) (byte6 (MAGIC_INS_POOL) g.bump g.kind)
    · have h64 := fun (t : SvmState) (v x o : UInt64) => hit64 t s v D r x o hr
      have h64z := fun (t : SvmState) (v x : UInt64) => hit64z t s v D r x hr
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      all_goals simp (config := { decide := true }) only [Nat.reduceMul, UInt64.reduceOfNat, h64, h64z,
        UInt64.reduceSub, UInt64.reduceToNat, Nat.reduceMod, ↓reduceIte]
  · have h168 : 168 ≤ (a - D).toNat := by omega
    have mz64 : ∀ (t : SvmState) (v : UInt64), (t.writeU64 D v).mem a = t.mem a := by
      intro t v
      have := mem_field64 t D 0 v a (by decide) h168
      rwa [UInt64.add_zero] at this
    have mz32 : ∀ (t : SvmState) (v : UInt32), (t.writeU32 D v).mem a = t.mem a := by
      intro t v
      have := mem_field32 t D 0 a v (by decide) h168
      rwa [UInt64.add_zero] at this
    simp (discharger := first | assumption | decide) only [mem_field64, mem_field32, mem_field8, mz64, mz32]

/-- The key regions bound by `InitPool` lie outside the pool record. -/
def InitPoolSep (pool mkt dex mint core : AccountView) : Prop :=
  KeySep (AccountView.keyPtr core) (AccountView.dataPtr pool) ∧
  KeySep (AccountView.keyPtr dex) (AccountView.dataPtr pool) ∧
  KeySep (AccountView.keyPtr mkt) (AccountView.dataPtr pool) ∧
  KeySep (AccountView.keyPtr mint) (AccountView.dataPtr pool)

private theorem bind_assoc' {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m.bind f).bind g = m.bind (fun x => (f x).bind g) := by
  funext s
  dsimp only [SolanaM.bind]
  cases m s
  all_goals rfl

private theorem bind_congr_at {α β : Type} (m : SolanaM α) (f g : α → SolanaM β) (s : SvmState)
    (h : ∀ r s', m s = .ok r s' → f r s' = g r s') : (m >>= f) s = (m >>= g) s := by
  dsimp only [Bind.bind, SolanaM.bind]
  cases hm : m s with
  | err _ _ => rfl
  | ok r s' => exact h r s' hm

private theorem ite_bind' {α β : Type} (p : Prop) [Decidable p] (t e : SolanaM α) (f : α → SolanaM β) :
    (if p then t else e).bind f = if p then t.bind f else e.bind f := by
  split
  all_goals rfl

private theorem pure_bind' {α β : Type} (x : α) (f : α → SolanaM β) : (SolanaM.pure x).bind f = f x := rfl

private theorem prefix_tail (p : LeanSVM.Verify.Query.Cursor InitPos) (hLen : p.ix.len >= 18)
    (hCore : KeySep (AccountView.keyPtr (p.slot .core)) (AccountView.dataPtr (p.slot .pool)))
    (hDex : KeySep (AccountView.keyPtr (p.slot .dex)) (AccountView.dataPtr (p.slot .pool)))
    (hMkt : KeySep (AccountView.keyPtr (p.slot .mkt)) (AccountView.dataPtr (p.slot .pool)))
    (hMint : KeySep (AccountView.keyPtr (p.slot .mint)) (AccountView.dataPtr (p.slot .pool))) :
    (initPoolPrefix p >>= fun g => (initPoolUpdate g).run (Pure.pure 0) p) =
      (initPoolPrefix p >>= fun g => initPoolTail (AccountView.dataPtr (p.slot .pool))
        (AccountView.keyPtr (p.slot .core)) (AccountView.keyPtr (p.slot .dex))
        (AccountView.keyPtr (p.slot .mkt)) (AccountView.keyPtr (p.slot .mint)) g) := by
  refine congrArg (fun k => initPoolPrefix p >>= k) (funext fun g => funext fun t => ?_)
  exact initPool_tail_eq p g t hLen hCore hDex hMkt hMint

set_option maxHeartbeats 4000000 in
/-- **Port equivalence**: the DSL-backed `handleInitPool` runs exactly like `initPoolSteps`. -/
theorem handleInitPool_eq_steps (input : Ptr) (s : SvmState)
    (hSep : ∀ pool payer mkt dex mint core sys ix pid s',
      parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, mkt, dex, mint, core, sys, ix, pid) s' →
      InitPoolSep pool mkt dex mint core) :
    handleInitPool input s = initPoolSteps input s := by
  unfold handleInitPool initPoolSteps
  refine bind_congr_at _ _ _ s fun r s' hP => ?_
  obtain ⟨pool, payer, mkt, dex, mint, core, sys, ix, pid⟩ := r
  obtain ⟨hCore, hDex, hMkt, hMint⟩ := hSep _ _ _ _ _ _ _ _ _ _ hP
  refine congrFun ?_ s'
  dsimp only
  by_cases hLen : ix.len >= 18
  · refine (prefix_tail (.fixed (fun i => match i with
      | .pool => pool
      | .payer => payer
      | .mkt => mkt
      | .dex => dex
      | .mint => mint
      | .core => core
      | .sys => sys) ix pid) hLen hCore hDex hMkt hMint).trans ?_
    dsimp only
    rw [Percolator.InsuranceModule.initPoolPrefix_eq]
    dsimp only
    unfold initPoolTail
    simp only [Bind.bind, Pure.pure, bind_assoc', ite_bind', pure_bind']
  · funext t
    change (initPoolPrefix _ >>= _) t = _
    rw [Percolator.InsuranceModule.initPoolPrefix_eq]
    dsimp only
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, hLen, decide_false, Bool.false_eq_true,
      ↓reduceIte, SolanaM.fail]

theorem keySep_of_setup {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (i j : Fin ms.length) (hne : j ≠ i) :
    KeySep (AccountView.keyPtr (S.slots.slotPtr i)) (AccountView.dataPtr (S.slots.slotPtr j)) := by
  have hmax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h168 : (168 : UInt64).toNat = 168 := rfl
  have hz : (0 : UInt64).toNat = 0 := rfl
  have d := S.key_data_disjoint (i := i) (j := j) hne (off := 0) (w := 168) (by omega)
  rw [UInt64.add_zero] at d
  intro n hn
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold spansDisjoint at d
  have hk := (AccountView.keyPtr (S.slots.slotPtr i)).toNat_lt
  have hd := (AccountView.dataPtr (S.slots.slotPtr j)).toNat_lt
  have hkLo : 168 < (AccountView.keyPtr (S.slots.slotPtr i)).toNat ∧
      (AccountView.keyPtr (S.slots.slotPtr i)).toNat + 32 < 2 ^ 64 := by
    have info := S.slots.slot_info (S.nonDup i)
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have e : (AccountView.keyPtr (S.slots.slotPtr i)).toNat = (S.slots.slotPtr i).toNat + 8 := by
      unfold AccountView.keyPtr
      have off : ABI.accKeyOffset.toNat = 8 := rfl
      rw [UInt64.toNat_add, off, Nat.mod_eq_of_lt (by
        have := info.2.1
        omega)]
    have := info.1
    have := info.2.1
    omega
  have hsum : (AccountView.keyPtr (S.slots.slotPtr i) + n).toNat =
      (AccountView.keyPtr (S.slots.slotPtr i)).toNat + n.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_sub, hsum]
  omega

/-- On a serialized transaction with seven parsed accounts the `InitPool` port condition holds. -/
theorem initPool_sep_of_setup {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (s : SvmState)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size)) :
    ∀ pool payer mkt dex mint core sys ix' pid' s',
      parseStrict7 ACC_MEM_LO PErr.aliasedAccounts s = .ok (pool, payer, mkt, dex, mint, core, sys, ix', pid') s' →
      InitPoolSep pool mkt dex mint core := by
  intro pool payer mkt dex mint core sys ix' pid' s' hParse
  obtain ⟨rfl, h7s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hv.parseStrict7_ok hParse
  have h7 : 7 ≤ ms.length := by
    rw [txAccSpecs_length] at h7s
    omega
  exact ⟨keySep_of_setup S ⟨5, by omega⟩ ⟨0, by omega⟩ (fun h => by cases h),
    keySep_of_setup S ⟨3, by omega⟩ ⟨0, by omega⟩ (fun h => by cases h),
    keySep_of_setup S ⟨2, by omega⟩ ⟨0, by omega⟩ (fun h => by cases h),
    keySep_of_setup S ⟨4, by omega⟩ ⟨0, by omega⟩ (fun h => by cases h)⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Insurance.Proofs."
