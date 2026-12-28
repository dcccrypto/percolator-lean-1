import Percolator.EwmaOracle
import Percolator.Oracles.Proofs.ChainlinkBounds

/-!
# Percolator.Oracles.Proofs.FeedBounds

Every read of a feed account is inside it: each reader checks the size before it reads.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.FeedBounds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.EwmaOracle

variable {n l : Nat} (x : Query.Inputs (Fin n)) (i : Fin n)

theorem seeCustom_bounded (now : Now) : (seeCustom (l := l) i now).bounded x := by
  unfold seeCustom
  svm_query_bounds [Nat.add_zero]

theorem seeChainlink_bounded (now : Now) : (seeChainlink (l := l) i now).bounded x := by
  unfold seeChainlink
  refine bounded_bind.mpr ⟨trivial, fun size read => bounded_bind.mpr ⟨trivial, fun _ long => ?_⟩⟩
  have held : UInt64.ofNat (x.acct i).data.size = size := Except.ok.inj read
  have header : size ≥ ChainlinkOff.headerTotal + ChainlinkOff.entrySize := by
    svm_query_ok [Nat.add_zero] at long
    exact long
  have head : ∀ (off : UInt64) (k : Nat), off.toNat + k ≤ 248 →
      off.toNat + k ≤ (UInt64.ofNat (x.acct i).data.size).toNat := fun off k le => by
    rw [held]
    exact Nat.le_trans le (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp header))
  refine bounded_bind.mpr ⟨head _ _ (by decide), fun _ _ => bounded_bind.mpr ⟨head _ _ (by decide),
    fun _ _ => bounded_bind.mpr ⟨head _ _ (by decide), fun _ _ => bounded_bind.mpr ⟨head _ _ (by decide),
    fun _ _ => bounded_bind.mpr ⟨head _ _ (by decide), fun len _ => bounded_bind.mpr ⟨head _ _ (by decide),
    fun cur _ => bounded_bind.mpr ⟨trivial, fun _ fits => ?_⟩⟩⟩⟩⟩⟩⟩
  have inside : ∀ off : UInt64, off.toNat + 8 ≤ ChainlinkOff.entrySize.toNat →
      (ChainlinkOff.headerTotal + (if len == 0 then 0 else (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64) *
          ChainlinkOff.entrySize + off).toNat + 8 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
    intro off within
    rw [held]
    simp only [beq_iff_eq]
    refine ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ ?_ within
    svm_query_ok [Nat.add_zero, beq_iff_eq] at fits
    exact fits
  have inside4 : ∀ off : UInt64, off.toNat + 8 ≤ ChainlinkOff.entrySize.toNat →
      (ChainlinkOff.headerTotal + (if len == 0 then 0 else (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64) *
          ChainlinkOff.entrySize + off).toNat + 4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat :=
    fun off within => Nat.le_trans (by omega) (inside off within)
  refine bounded_bind.mpr ⟨inside _ (by decide), fun _ _ => bounded_bind.mpr ⟨inside4 _ (by decide),
    fun _ _ => bounded_bind.mpr ⟨inside _ (by decide), fun _ _ => bounded_bind.mpr ⟨inside _ (by decide),
    fun _ _ => bounded_bind.mpr ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩

theorem seeSwitchboard_bounded (now : Now) : (seeSwitchboard (l := l) i now).bounded x := by
  unfold seeSwitchboard
  svm_query_bounds [Nat.add_zero]

theorem quoteOf_bounded (pyth : Bool) (now : Now) (maxAge : UInt64) (see : Now → Query (Fin n) l Seen)
    (read : (see now).bounded x) : (quoteOf pyth now maxAge see).bounded x := by
  refine ⟨read, fun s _ => ?_⟩
  svm_query_bounds [Nat.add_zero]

theorem customQuote_bounded (now maxAge : UInt64) :
    (quoteOf (l := l) false ⟨now, 0⟩ maxAge (seeCustom i)).bounded x :=
  quoteOf_bounded x _ _ _ _ (seeCustom_bounded x i _)

theorem chainlinkQuote_bounded (now : Now) (maxAge : UInt64) :
    (quoteOf (l := l) true now maxAge (seeChainlink i)).bounded x :=
  quoteOf_bounded x _ _ _ _ (seeChainlink_bounded x i _)

theorem switchboardQuote_bounded (now maxAge : UInt64) :
    (quoteOf (l := l) false ⟨now, 0⟩ maxAge (seeSwitchboard i)).bounded x :=
  quoteOf_bounded x _ _ _ _ (seeSwitchboard_bounded x i _)

/-- The id is compared only once the account is known to be long enough. -/
theorem seePyth_bounded (now : Now) (pin : Bool) (fid : Query.Key (Fin n)) (other : fid.fits x) :
    (seePyth (l := l) i now pin fid).bounded x := by
  unfold seePyth
  svm_query_bounds [Nat.add_zero]
  all_goals exact other

theorem pythQuote_bounded (pin : Bool) (fid : Query.Key (Fin n)) (now : Now) (maxAge : UInt64) (other : fid.fits x) :
    (quoteOf (l := l) true now maxAge (seePyth i · pin fid)).bounded x :=
  quoteOf_bounded x _ _ _ _ (seePyth_bounded x i _ _ _ other)

/-- A Pyth account that was read is long enough for every word of the format. -/
theorem pythQuote_long {pin : Bool} {fid : Query.Key (Fin n)} {now : Now} {maxAge : UInt64} {q : Quote}
    (read : (quoteOf (l := l) true now maxAge (seePyth i · pin fid)).eval x = .ok q) :
    PythOff.minSize ≤ UInt64.ofNat (x.acct i).data.size := by
  unfold quoteOf seePyth at read
  svm_query_ok [Nat.add_zero] at read
  obtain ⟨_, ⟨long, _⟩, _⟩ := read
  exact long

end Percolator.Oracles.Proofs.FeedBounds
