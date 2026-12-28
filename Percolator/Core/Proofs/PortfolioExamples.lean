import Percolator.Core.Proofs.PortfolioWorlds
import Percolator.Core.Proofs.StoryStages

/-! # Refresh and mode 0: examples (sentence 16) -/
namespace Percolator.Core.Proofs.PortfolioExamples
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit.PortfolioText.Call (sum)
open Percolator.Core.Proofs.PortfolioWorkable

variable {w : World}

/-! ### The call -/

variable (w) in
def metas : List TxAccMeta :=
  { key := key 10, isWritable := false } :: { key := key 12, isWritable := true } ::
    w.specs.map fun s => { key := place s, isWritable := true }

/-- A call by nobody in particular: no signature. -/
def call {op : UInt8} (ix : ByteArray) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op)
    (fits : AgaveTxBounds (chain w) (metas w) [] ix) : Call op where
  c := chain w
  pid := key 1
  sg := []
  ix := ix
  metas := metas w
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_add_left ..
  fits := fits
  opcode := opcode
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-! ### The same sums, from the list of positions alone -/

variable (w) in
section
def gain (s : Spec) : Nat :=
  ((legOf s).posPnl.toNat + resultOf (marketOf s) (marketOf s).totalPosPnl.toNat (legOf s)).toNat
def loss (s : Spec) : Nat :=
  (-((legOf s).posPnl.toNat + resultOf (marketOf s) (marketOf s).totalPosPnl.toNat (legOf s))).toNat
def left (s : Spec) : Nat := s.lock.toNat - loss s
def kept (s : Spec) : Nat := min (left s) (mm (legOf s) (marketOf s))
def debt (s : Spec) : Nat := loss s - s.lock.toNat
def paid (s : Spec) : Nat :=
  payable (marketOf s) ((marketOf s).totalPosPnl.toNat - s.unpaid.toNat + gain s) (gain s)
end
variable (w) in
def free : Nat := w.capital.toNat + (w.specs.map fun s => left s - kept s + paid s).sum
variable (w) in
def missing (s : Spec) : Nat := debt s - (free w - ((w.specs.filter (·.id < s.id)).map debt).sum)

section
variable (h : Holds w) {op : UInt8} {ix : ByteArray} {opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op}
  {fits : AgaveTxBounds (chain w) (metas w) [] ix}
include h

theorem mine_eq : (call ix opcode fits).mine = w.specs.map legOf := mine_is h
theorem m_eq {s : Spec} (m : s ∈ w.specs) : (call ix opcode fits).m (legOf s) = marketOf s := market_rec h m
theorem h_eq : (call ix opcode fits).h = headerOf w := portfolio_rec h
theorem gain_eq {s : Spec} (m : s ∈ w.specs) : (call ix opcode fits).gain (legOf s) = gain s := by
  unfold Call.gain Call.result
  rw [m_eq h m]
  rfl
theorem loss_eq {s : Spec} (m : s ∈ w.specs) : (call ix opcode fits).loss (legOf s) = loss s := by
  unfold Call.loss Call.result
  rw [m_eq h m]
  rfl
theorem left_eq {s : Spec} (m : s ∈ w.specs) : (call ix opcode fits).left (legOf s) = left s := by
  unfold Call.left
  rw [loss_eq h m]
  rfl
theorem kept_eq {s : Spec} (m : s ∈ w.specs) : (call ix opcode fits).kept (legOf s) = kept s := by
  unfold Call.kept
  rw [left_eq h m, m_eq h m]
  rfl
theorem debt_eq {s : Spec} (m : s ∈ w.specs) : (call ix opcode fits).debt (legOf s) = debt s := by
  unfold Call.debt
  rw [loss_eq h m]
  rfl
theorem paid_eq {s : Spec} (m : s ∈ w.specs) : (call ix opcode fits).paid (legOf s) = paid s := by
  unfold Call.paid
  dsimp only
  rw [m_eq h m, gain_eq h m]
  rfl
theorem free_eq : (call ix opcode fits).free = free w := by
  unfold Call.free sum
  rw [h_eq h, mine_eq h, List.map_map]
  refine congrArg (w.capital.toNat + ·) (congrArg List.sum (List.map_congr_left fun s m => ?_))
  dsimp only [Function.comp_apply]
  rw [left_eq h m, kept_eq h m, paid_eq h m]
theorem missing_eq {s : Spec} (m : s ∈ w.specs) : (call ix opcode fits).missing (legOf s) = missing w s := by
  unfold Call.missing Call.older sum
  rw [debt_eq h m, free_eq h, mine_eq h, List.filter_map, List.map_map]
  unfold missing
  refine congrArg (fun n => debt s - (free w - n)) (congrArg List.sum ?_)
  change (List.filter (·.id < s.id) w.specs).map _ = _
  exact List.map_congr_left fun a m => debt_eq h (List.mem_filter.mp m).1

omit h in
theorem passed_eq : (call ix opcode fits).markets.map (·.key) = w.specs.map place := by
  change ((w.specs.map _).map _).map _ = _
  rw [List.map_map, List.map_map]
  rfl

/-- Everything sentence 15 needs. -/
theorem works :
    (ix = ⟨#[IxOp.refreshLeg]⟩ → (∀ l ∈ (call ix opcode fits).mine, ¬ (call ix opcode fits).Broke l) →
      (call ix opcode fits).ok) ∧
    (ix = ⟨#[IxOp.liquidate]⟩ → (∃ l ∈ (call ix opcode fits).mine, (call ix opcode fits).Broke l) ∨
        (call ix opcode fits).spare = 0 →
      (∀ l ∈ (call ix opcode fits).mine, (call ix opcode fits).Broke l →
        ((call ix opcode fits).m l).status = STATUS_WINDDOWN ∨ (((call ix opcode fits).m l).status = STATUS_ACTIVE ∧
          Young (chain w) ((call ix opcode fits).m l))) → (call ix opcode fits).ok) :=
  @oneOfThemWorks op (call ix opcode fits) (key 13) (sane h) (backed h)
  (by rw [show (call ix opcode fits).c = chain w from rfl, few_tokens h]; decide) (is_dex h)
  (is_portfolio h)
  (by
    rw [passed_eq, mine_eq h, List.map_map]
    exact .refl _)
  (by
    have : (call ix opcode fits).markets.map (fun k => (marketAt (chain w) k.key).marketId.toNat) =
        w.specs.map (·.id.toNat) := by
      have := congrArg (List.map fun k => (marketAt (chain w) k).marketId.toNat)
        (passed_eq (opcode := opcode) (fits := fits))
      rw [List.map_map, List.map_map] at this
      refine this.trans (List.map_congr_left fun s m => ?_)
      dsimp only [Function.comp_apply]
      rw [market_rec h m]
      rfl
    exact this ▸ h.up)
  (by
    change metaIsWritable (metas w) (key 12) = true
    unfold metas metaIsWritable
    simp)
  (fun k m => by
    obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
    obtain ⟨s, ms, rfl⟩ := List.mem_map.mp (show t ∈ w.specs.map _ from mt)
    change metaIsWritable (metas w) (place s) = true
    unfold metaIsWritable
    exact List.any_eq_true.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mt), by simp⟩)
end

theorem refresh_happens (h : Holds w) (fits : AgaveTxBounds (chain w) (metas w) [] ⟨#[IxOp.refreshLeg]⟩)
    (none : ∀ s ∈ w.specs, missing w s = 0) :
    (call (w := w) (op := IxOp.refreshLeg) ⟨#[IxOp.refreshLeg]⟩ (by decide) fits).Happened := by
  refine ⟨(works h).1 rfl fun l m => ?_, sane h⟩
  rw [mine_eq h] at m
  obtain ⟨s, ms, rfl⟩ := List.mem_map.mp m
  unfold Call.Broke
  rw [missing_eq h ms, none s ms]
  exact Nat.lt_irrefl _

theorem close_happens (h : Holds w) (fits : AgaveTxBounds (chain w) (metas w) [] ⟨#[IxOp.liquidate]⟩)
    (some : (∃ s ∈ w.specs, 0 < missing w s) ∨ free w ≤ (w.specs.map debt).sum)
    (may : ∀ s ∈ w.specs, s.status = STATUS_WINDDOWN ∨ (s.status = STATUS_ACTIVE ∧
      (1000000 : UInt64) ≠ 0 ∧ 100 ≤ s.last.toNat + 10)) :
    (call (w := w) (op := IxOp.liquidate) ⟨#[IxOp.liquidate]⟩ (by decide) fits).Happened := by
  refine ⟨(works h).2 rfl ?_ fun l m _ => ?_, sane h⟩
  · rcases some with ⟨s, m, broke⟩ | none
    · refine .inl ⟨legOf s, by rw [mine_eq h]; exact List.mem_map.mpr ⟨s, m, rfl⟩, ?_⟩
      unfold Call.Broke
      rw [missing_eq h m]
      exact broke
    · refine .inr ?_
      unfold Call.spare Call.sum
      rw [free_eq h, mine_eq h, List.map_map]
      refine Nat.sub_eq_zero_of_le (Nat.le_trans none (Nat.le_of_eq ?_))
      exact congrArg List.sum (List.map_congr_left fun s m => (debt_eq h m).symm)
  · rw [mine_eq h] at m
    obtain ⟨s, ms, rfl⟩ := List.mem_map.mp m
    rw [m_eq h ms]
    exact may s ms

/-! ### The examples: 10000 index points are worth 1 -/

def won (id : UInt64) (much pool : UInt64) : Spec := { id, entryK := 100000000 - much * 10000, pool }
def lost (id : UInt64) (much : UInt64) : Spec := { id, entryK := 100000000 + much * 10000 }
def claim (id : UInt64) : Spec :=
  { id, status := STATUS_RESOLVED, side := SIDE_FLAT, units := 0, unpaid := 4, lock := 0 }

def eight : World := ⟨10, [lost 1 0, lost 2 0, lost 3 0, lost 4 0, lost 5 0, lost 6 0, lost 7 0, lost 8 0]⟩
def isPaid : World := ⟨0, [won 1 7 10]⟩
def waits : World := ⟨0, [won 1 7 0]⟩
def inPart : World := ⟨0, [{ won 1 7 3 with lock := 0 }]⟩
def nets : World := ⟨2, [lost 1 9, won 2 7 10]⟩
def oldPrice : World := ⟨5, [lost 1 3, { lost 2 0 with last := 50 }]⟩
def nextToClaim : World := ⟨5, [claim 1, lost 2 3]⟩
def oneBroke : World := ⟨0, [lost 1 9, lost 2 0]⟩
def twoBroke : World := ⟨0, [lost 1 9, lost 2 9]⟩
def ending : World := ⟨0, [{ lost 1 9 with status := STATUS_WINDDOWN, last := 50 }]⟩
def newerBroke : World := ⟨4, [lost 1 9, lost 2 9]⟩
/-- A position of 10^6 that lost 4 of its 5. One price step is 1000, and so is the fee. Nobody owes
    anything, and no money is free. -/
def almostEmpty : Spec := { lost 1 4 with bps := 10 }
def oneSpent : World := ⟨0, [almostEmpty]⟩
/-- A position that lost 9 and has 5, in a market whose buffer has 10. -/
def short : Spec := { lost 1 9 with buffer := 10 }
def bufferPays : World := ⟨0, [short]⟩
/-- The same for who is short: once the buffer pays, once there is none. -/
def shortSide : Spec := { short with side := SIDE_SHORT }
def shortNoBuffer : Spec := { shortSide with buffer := 0 }
/-- A gain of 4 in a resolved market that pays in full, and whose buffer has a key. -/
def keyed : Spec := { claim 1 with pool := 4, num := 4, den := 4, buffer := 10, bufferKey := 8 }

/-! Reading through a function is much faster for the kernel than walking the list of bytes each time. -/

section
open Percolator.Core.Proofs.ClearPosition.Examples (word half)
variable (size : Nat) (ws : List (Nat × UInt64))

/-- A word at a multiple of 8 is the number in the list: one lookup, not one for each byte. -/
def wordOf (o : Nat) : UInt64 := if o % 8 = 0 ∧ o + 8 ≤ size then (ws.lookup o).getD 0 else word (byte size ws) o

theorem word_fast (o : Nat) : byteArrayReadU64 (bytes size ws) o = wordOf size ws o := by
  have plain : byteArrayReadU64 (bytes size ws) o = word (byte size ws) o := by
    simp only [byteArrayReadU64, byteArrayReadU32, read_byte, word, half]
  rw [plain]
  unfold wordOf
  split
  · next h =>
    have each (k : Nat) (lt : k < 8) : byte size ws (o + k) =
        ⟨(((ws.lookup o).getD 0).toBitVec >>> (8 * k)).setWidth 8⟩ := by
      unfold byte
      rw [ite_eq_left (by omega), show (o + k) / 8 * 8 = o by omega, show (o + k) % 8 = k by omega]
      apply UInt8.toBitVec_inj.mp
      rw [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    refine Eq.trans ?_ (Story.bytes_join _)
    simp only [word, half, Nat.add_assoc, Nat.zero_add, Nat.reduceAdd]
    rw [show byte size ws o = _ from each 0 (by decide), each 1 (by decide), each 2 (by decide), each 3 (by decide),
      each 4 (by decide), each 5 (by decide), each 6 (by decide), each 7 (by decide)]
    rfl
  · rfl

/-- The position whose record starts at `o`. -/
def legAt (o : Nat) : Rec.Leg :=
  let g := byte size ws
  let w := wordOf size ws
  ⟨g o, g (o + 1), (g (o + 2)).toUInt16 ||| ((g (o + 3)).toUInt16 <<< 8), half g (o + 4), w (o + 8),
    ⟨w (o + 16), w (o + 24), w (o + 32), w (o + 40)⟩, w (o + 48), w (o + 56), w (o + 64), w (o + 72), w (o + 80),
    w (o + 88)⟩

theorem leg_fast (j : Nat) : positionIn (bytes size ws) j = legAt size ws (136 + j * 96) := by
  have h (o : Nat) : byteArrayReadU32 (bytes size ws) o = half (byte size ws) o := by
    simp only [byteArrayReadU32, read_byte, half]
  rw [Percolator.Core.Proofs.Words.positionIn_eq]
  simp only [Percolator.Core.Proofs.Words.legFrom, legAt, byteArrayReadPubkey, byteArrayReadU16, h, word_fast,
    read_byte, Nat.add_assoc]
end

instance (w : World) (ix : ByteArray) : Decidable (AgaveTxBounds (chain w) (metas w) [] ix) := by
  unfold AgaveTxBounds
  infer_instance

local macro "holds!" : term => `(⟨by decide +kernel, by
    simp only [marketHolds, Limits, Rec.Market.readBytes, word_fast, byteArrayReadPubkey, byteArrayReadU32,
      byteArrayReadU16, read_byte]
    decide +kernel, by decide +kernel, by decide +kernel, by
    simp only [Rec.Portfolio.readBytes, byteArrayReadPubkey, word_fast, byteArrayReadU32, read_byte]
    decide +kernel, by
    simp only [byteArrayReadU32, read_byte]
    decide +kernel, by
    simp only [leg_fast]
    decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)

theorem eight_ : Holds eight := holds!
theorem isPaid_ : Holds isPaid := holds!
theorem waits_ : Holds waits := holds!
theorem inPart_ : Holds inPart := holds!
theorem nets_ : Holds nets := holds!
theorem oldPrice_ : Holds oldPrice := holds!
theorem nextToClaim_ : Holds nextToClaim := holds!
theorem oneBroke_ : Holds oneBroke := holds!
theorem twoBroke_ : Holds twoBroke := holds!
theorem ending_ : Holds ending := holds!
theorem newerBroke_ : Holds newerBroke := holds!
theorem oneSpent_ : Holds oneSpent := holds!
theorem bufferPays_ : Holds bufferPays := holds!
theorem shortSide_ : Holds ⟨0, [shortSide]⟩ := holds!
theorem shortNoBuffer_ : Holds ⟨0, [shortNoBuffer]⟩ := holds!
theorem keyed_ : Holds ⟨0, [keyed]⟩ := holds!

/-- The position of `s`, a member of the list. -/
theorem in_mine (h : Holds w) {op : UInt8} {ix : ByteArray} {opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op}
    {fits : AgaveTxBounds (chain w) (metas w) [] ix} {s : Spec} (m : s ∈ w.specs) :
    legOf s ∈ (call ix opcode fits).mine := by
  rw [mine_eq h]
  exact List.mem_map.mpr ⟨s, m, rfl⟩

local macro "here" : term => `(by simp [eight, isPaid, waits, inPart, nets, oldPrice, nextToClaim, oneBroke, twoBroke,
  ending, newerBroke, oneSpent])
local macro "refreshed " h:term : term => `(refresh_happens $h (by decide +kernel) (by decide +kernel))
local macro "closed " h:term : term => `(close_happens $h (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Sentence 16. -/
theorem examples : Examples := by
  refine ⟨⟨_, refreshed eight_, rfl, ?_⟩, ⟨_, refreshed isPaid_, rfl, _, in_mine isPaid_ (s := won 1 7 10) here, ?_⟩,
    ⟨_, refreshed waits_, rfl, _, in_mine waits_ (s := won 1 7 0) here, ?_⟩,
    ⟨_, refreshed inPart_, rfl, _, in_mine inPart_ (s := { won 1 7 3 with lock := 0 }) here, ?_⟩,
    ⟨_, refreshed nets_, rfl, _, in_mine nets_ (s := lost 1 9) here, _, in_mine nets_ (s := won 2 7 10) here, ?_⟩,
    ⟨_, refreshed oldPrice_, rfl, ⟨_, in_mine oldPrice_ (s := lost 1 3) here, ?_⟩,
      ⟨_, in_mine oldPrice_ (s := { lost 2 0 with last := 50 }) here, ?_⟩⟩,
    ⟨_, refreshed nextToClaim_, rfl, ⟨_, in_mine nextToClaim_ (s := claim 1) here, ?_⟩,
      ⟨_, in_mine nextToClaim_ (s := lost 2 3) here, ?_⟩⟩,
    ⟨_, rfl, closed oneBroke_, rfl, ⟨_, in_mine oneBroke_ (s := lost 1 9) here, ?_⟩,
      ⟨_, in_mine oneBroke_ (s := lost 2 0) here, ?_⟩⟩,
    ⟨_, rfl, closed twoBroke_, rfl, _, in_mine twoBroke_ (s := lost 1 9) here,
      _, in_mine twoBroke_ (s := lost 2 9) here, ?_⟩,
    ⟨_, rfl, closed ending_, rfl,
      _, in_mine ending_ (s := { lost 1 9 with status := STATUS_WINDDOWN, last := 50 }) here, ?_⟩,
    ⟨_, rfl, closed oneSpent_, rfl, ?_, _, in_mine oneSpent_ (s := almostEmpty) here, ?_⟩,
    ⟨_, rfl, closed newerBroke_, rfl, _, in_mine newerBroke_ (s := lost 1 9) here,
      _, in_mine newerBroke_ (s := lost 2 9) here, ?_⟩⟩
  · exact (congrArg List.length (mine_eq eight_)).trans rfl
  · rw [paid_eq isPaid_ here]
    decide +kernel
  · rw [paid_eq waits_ here, gain_eq waits_ here]
    decide +kernel
  · have only : inPart.specs = [{ won 1 7 3 with lock := 0 }] := rfl
    unfold Call.spare Call.sum
    rw [paid_eq inPart_ here, gain_eq inPart_ here, free_eq inPart_, mine_eq inPart_, only]
    simp only [List.map_cons, List.map_nil, Call.lacks]
    rw [debt_eq inPart_ here, m_eq inPart_ here, kept_eq inPart_ here]
    decide +kernel
  · rw [debt_eq nets_ here, paid_eq nets_ here, h_eq nets_]
    decide +kernel
  · rw [loss_eq oldPrice_ here]
    decide +kernel
  · rw [m_eq oldPrice_ here]
    exact ⟨by decide, by unfold Young; exact (by decide : ¬ ((1000000 : UInt64) ≠ 0 ∧ 100 ≤ 50 + 10))⟩
  · rw [m_eq nextToClaim_ here]
    decide +kernel
  · rw [loss_eq nextToClaim_ here]
    decide +kernel
  · unfold Call.Broke
    rw [missing_eq oneBroke_ here]
    decide +kernel
  · unfold Call.Broke
    rw [missing_eq oneBroke_ here, kept_eq oneBroke_ here]
    decide +kernel
  · unfold Call.Broke
    rw [missing_eq twoBroke_ here, missing_eq twoBroke_ here]
    decide +kernel
  · unfold Call.Broke
    rw [missing_eq ending_ here, m_eq ending_ here]
    decide +kernel
  · intro l m
    rw [mine_eq oneSpent_] at m
    obtain rfl := List.mem_singleton.mp (show l ∈ [legOf almostEmpty] from m)
    unfold Call.Broke
    rw [missing_eq oneSpent_ here]
    decide +kernel
  · unfold Call.Spent
    rw [m_eq oneSpent_ here, kept_eq oneSpent_ here, gain_eq oneSpent_ here, paid_eq oneSpent_ here]
    unfold Young
    decide +kernel
  · unfold Call.Broke
    rw [missing_eq newerBroke_ here, missing_eq newerBroke_ here, debt_eq newerBroke_ here]
    decide +kernel

end Percolator.Core.Proofs.PortfolioExamples
