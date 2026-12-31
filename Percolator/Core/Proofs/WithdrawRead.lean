import Percolator.Core.Impl.WithdrawCollateral
import Percolator.Core.Proofs.Position
import Percolator.Core.Proofs.Records

/-! What Core Op 7 checks and computes, as facts about the accounts. -/
namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.Withdraw
open Percolator.Core.Impl.Withdraw.Withdraw

/-- The spec of the portfolio, which is written. -/
abbrev pflSpec : AccountSpec (Fin 7) := Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true }

theorem safe (now : UInt64) : (withdraw now).toUpdateN.Safe := by
  refine (withdraw now).toVerifiedHandlerN.safe (tSpecs := fun _ => pflSpec)
    (fun i j ne => absurd (Subsingleton.elim i j) ne) (fun i => ?_) (fun i => rfl) (fun i => rfl)
    (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · exact .tail _ (.head _)
  · intro f hf
    change f ∈ [(Rec.Portfolio.capitalOff, _), (0, Rec.Portfolio.cleanWord)] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · change (104 : UInt64).toNat + 8 ≤ Rec.Portfolio.accountSize.toNat
      decide
    · change (0 : UInt64).toNat + 8 ≤ Rec.Portfolio.accountSize.toNat
      decide

private theorem bound_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Inputs ι}
    (first : q.bounded x) (rest : ∀ a, (f a).bounded x) : (q >>= f).bounded x := ⟨first, fun a _ => rest a⟩

theorem bounded (now : UInt64) : (withdraw now).toUpdateN.Bounded := by
  refine (withdraw now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [withdraw, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨trivial, (by decide : (0 : UInt64).toNat + 4 ≤ Rec.Dex.size.toNat)⟩
    · exact ⟨trivial, (by decide : (0 : UInt64).toNat + 4 ≤ Rec.Portfolio.accountSize.toNat)⟩
    · exact ⟨trivial, trivial⟩
  have dexSize : UInt64.ofNat (x.acct dex).data.size = Rec.Dex.size :=
    (sat (dex, Rec.Dex.account {}) (.head _)).exactSize _ rfl
  have pflSize : UInt64.ofNat (x.acct pfl).data.size = Rec.Portfolio.accountSize :=
    (sat (pfl, pflSpec) (.tail _ (.head _))).exactSize _ rfl
  have inDex (off : UInt64) (n : Nat) (h : off.toNat + n ≤ Rec.Dex.size.toNat) : Fits x dex off n := by
    unfold Fits
    rw [dexSize]
    exact h
  have inPfl (off : UInt64) (n : Nat) (h : off.toNat + n ≤ Rec.Portfolio.accountSize.toNat) : Fits x pfl off n := by
    unfold Fits
    rw [pflSize]
    exact h
  have places := positionsReady_bounded (l := (9 : UInt64).toNat) (now := now) pflSize
  dsimp only [withdraw]
  repeat' first
    | exact places
    | exact trivial
    | exact inDex _ _ (by decide)
    | exact inPfl _ _ (by decide)
    | exact ⟨trivial, trivial⟩
    | exact ⟨inPfl _ _ (by decide), trivial⟩
    | exact ⟨inDex _ _ (by decide), trivial⟩
    | exact (by decide : (1 : UInt64).toNat + 8 ≤ (9 : UInt64).toNat)
    | refine bound_bind ?_ fun _ => ?_

/-- The records that the handler reads. -/
abbrev portfolio (x : Inputs (Fin 7)) : Rec.Portfolio := Rec.Portfolio.readBytes (x.acct pfl).data
abbrev dexAt (x : Inputs (Fin 7)) : Rec.Dex := Rec.Dex.readBytes (x.acct dex).data

/-- What is taken out: the number in the data, or all free money for 0. -/
def taken (x : Inputs (Fin 7)) : UInt64 :=
  if byteArrayReadU64 x.ix 1 = 0 then (portfolio x).capital else byteArrayReadU64 x.ix 1

/-- What the program checks about the accounts, apart from the open positions. -/
structure Linked (x : Inputs (Fin 7)) : Prop where
  dexIs : (portfolio x).dex = x.key dex
  ownerIs : (portfolio x).owner = x.key owner
  mintIs : (dexAt x).quoteMint = x.key mint
  vaultIs : (dexAt x).vaultPda = x.key vault
  destLives : (x.acct dest).lamports ≠ 0
  vaultLives : (x.acct vault).lamports ≠ 0
  amount : 0 < taken x

/-- What a successful read returns. -/
def seen (x : Inputs (Fin 7)) : Seen where
  amount := taken x
  free := (portfolio x).capital
  locked := (portfolio x).totalLockedMm
  margin := (portfolio x).totalIm
  decimals := (dexAt x).decimals
  bump := (dexAt x).vaultBump

/-- The read succeeds exactly when the accounts belong together and every open position is ready. -/
theorem read_iff {x : Inputs (Fin 7)} {now : UInt64} {r : Seen} :
    (withdraw now).read.eval x = .ok r ↔ r = seen x ∧ Linked x ∧
      ∀ j < MAX_LEGS.toNat, isOpen (Audit.positionIn (x.acct pfl).data j) = true →
        HasReadyMarket now x.pid x.rest (Audit.positionIn (x.acct pfl).data j) := by
  rw [← positionsReady_iff (l := (9 : UInt64).toNat)]
  dsimp only [withdraw, Rec.Portfolio.q.dex, Rec.Portfolio.q.owner, Rec.Dex.q.quoteMint, Rec.Dex.q.vaultPda,
    Rec.Portfolio.q.capital, Rec.Portfolio.q.totalLockedMm, Rec.Portfolio.q.totalIm, Rec.Dex.q.decimals,
    Rec.Dex.q.vaultBump]
  simp only [query_bind, Query.same, Query.check, Query.arg, Query.word, Query.byte, Key.get, Query.requireLamports,
    Query.lamports, Except.ok.injEq, exists_eq_left', exists_unit, succeeds_test, and_true, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h⟩
    exact ⟨(Except.ok.inj h).symm, ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3,
      of_decide_eq_true h4, h5, h6, h7⟩, h8⟩
  · rintro ⟨rfl, ⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩
    exact ⟨decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4, h5, h6, h7, h8, rfl⟩

private theorem scalar_bind {α β : Type} {a : Scalar α} {f : α → Scalar β} {b : β} :
    (a >>= f).eval = .ok b ↔ ∃ v, a.eval = .ok v ∧ (f v).eval = .ok b := succeeds_bind

/-- The sums work out exactly when the free money pays the amount and what stays covers the initial margin. -/
theorem left_iff {r : Seen} {new : UInt64} : (left r).eval = .ok new ↔ new = r.free - r.amount ∧ r.amount ≤ r.free ∧
    r.free.toNat - r.amount.toNat + r.locked.toNat < 2 ^ 64 ∧
    r.margin.toNat ≤ r.free.toNat - r.amount.toNat + r.locked.toNat := by
  have pay {a b v : UInt64} : (Scalar.sub a b).eval = .ok v ↔ b ≤ a ∧ a - b = v := succeeds_test
  have sum {a b v : UInt64} : (Scalar.add a b).eval = .ok v ↔ a.toNat + b.toNat < 2 ^ 64 ∧ a + b = v := succeeds_test
  have test {b : Bool} {e : UInt64} : (Scalar.require b e).eval = .ok () ↔ b = true :=
    succeeds_test.trans (and_iff_left rfl)
  unfold left
  simp only [scalar_bind, exists_unit, pay, sum, test, decide_eq_true_eq, and_assoc, exists_and_left, exists_eq_left',
    ge_iff_le, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨h1, -, h2, h3, h4⟩
    have less := UInt64.toNat_sub_of_le r.free r.amount (UInt64.le_iff_toNat_le.mpr h1)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h2, less] at h3
    exact ⟨(Except.ok.inj h4).symm, h1, less ▸ h2, h3⟩
  · rintro ⟨rfl, h1, h2, h3⟩
    have less := UInt64.toNat_sub_of_le r.free r.amount (UInt64.le_iff_toNat_le.mpr h1)
    refine ⟨h1, h1, less.symm ▸ h2, ?_, rfl⟩
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (less.symm ▸ h2), less]
    exact h3

end Percolator.Core.Proofs.Withdraw
