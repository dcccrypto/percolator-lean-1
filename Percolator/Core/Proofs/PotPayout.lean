import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.Settle
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.ExactAccounts
import Percolator.Core.Proofs.Committed
import Percolator.Core.Proofs.Booked
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Proofs.Records
import Percolator.Core.Proofs.VaultPays
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.BankruptcyBufferStays

/-!
# Percolator.Core.Proofs.PotPayout

Proofs of `Percolator.Core.Audit.PotPayout`: Ops 9, 25 and 21.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl.PotPayout
open Percolator.Core.Impl.ClaimReward (claim claimEntry)
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Payment

/-- The handler of a pot. -/
def Pot.handler : Pot → UInt64 → Handler 1 (Fin 7) 9 Seen UInt64
  | .crossMarginBuffer => Impl.PotPayout.crossMarginBuffer
  | .bankruptcyBuffer => Impl.PotPayout.bankruptcyBuffer
  | .reward => claim

theorem crossMarginBufferEntry_eq : crossMarginBufferEntry =
    exactly 7 (Handler.entry Impl.PotPayout.crossMarginBuffer LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem bankruptcyBufferEntry_eq : bankruptcyBufferEntry =
    exactly 7 (Handler.entry Impl.PotPayout.bankruptcyBuffer LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem claimEntry_eq : claimEntry =
    exactly 7 (Handler.entry claim LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

/-- A call of this operation runs its handler. -/
theorem Pot.routed (pot : Pot) : Attempt.Routes Percolator.Core.program pot.op (
    exactly 7 (Handler.entry pot.handler LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument) := by
  cases pot
  · exact crossMarginBufferEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows, Pot.op])
  · exact bankruptcyBufferEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows, Pot.op])
  · exact claimEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows, Pot.op])

theorem safe (pot : Pot) (now : UInt64) : (pot.handler now).toUpdateN.Safe := by
  cases pot
  all_goals
    refine (Pot.handler _ now).toVerifiedHandlerN.safe
      (tSpecs := fun _ => Rec.Market.account { writable := true })
      (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .tail _ (.tail _ (.head _)))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
    exact Rec.Market.set_fits _ _ (by decide)

theorem bounded (pot : Pot) (now : UInt64) : (pot.handler now).toUpdateN.Bounded := by
  cases pot
  all_goals
    refine (Pot.handler _ now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
    · simp only [Pot.handler, Impl.PotPayout.crossMarginBuffer, Impl.PotPayout.bankruptcyBuffer, claim, withdraw,
        List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, show 0 + 4 ≤ 80 by decide⟩
      · exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
    · have dexSize : UInt64.ofNat (x.acct PotPayout.dex).data.size = 80 :=
        (sat _ (.tail _ (.head _))).exactSize 80 rfl
      have mktSize : UInt64.ofNat (x.acct PotPayout.mkt).data.size = Rec.Market.size :=
        (sat _ (.tail _ (.tail _ (.head _)))).exactSize _ rfl
      simp only [Pot.handler, Impl.PotPayout.crossMarginBuffer, Impl.PotPayout.bankruptcyBuffer, claim, withdraw]
      repeat' first
        | exact trivial
        | apply And.intro
        | intro _ _
      all_goals
        first
          | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct PotPayout.mkt).data.size).toNat
             rw [mktSize]
             decide)
          | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct PotPayout.dex).data.size).toNat
             rw [dexSize]
             decide)

/-! ### What the handler reads and computes -/

private theorem maxFront (x : Inputs (Fin 7)) (b : UInt16) :
    (Query.u16 (l := 9) PotPayout.mkt 6).eval x = .ok b ↔
      (Rec.Market.readBytes (x.acct PotPayout.mkt).data).maxFrontBps = b := by
  rw [Query.u16_eval _ _ _ (by decide)]
  exact ⟨Except.ok.inj, congrArg _⟩

private theorem nothing {a b : Backing} {x : Inputs (Fin 7)} :
    (Query.pure a : Query (Fin 7) 9 Backing).eval x = .ok b ↔ a = b := ⟨Except.ok.inj, congrArg _⟩

/-- What is taken when the data ask for `asked`. -/
def Pot.taken : Pot → UInt64 → Rec.Market → UInt64
  | .reward, asked, m => if asked = 0 then m.rewardAccrued else asked
  | _, asked, _ => asked

/-- What the pot's rule reads. -/
def backingOf : Pot → Rec.Market → Backing
  | .crossMarginBuffer, m =>
    { lendBps := m.maxFrontBps.toUInt64, cash := m.realizedPool,
      owed := if m.status == STATUS_RESOLVED then 0 else m.totalPosPnl, lent := m.crossMarginLent }
  | .bankruptcyBuffer, m => { mark := m.markPrice, longs := m.oiLong, shorts := m.oiShort,
                              stayBps := m.minBankruptcyBufferBps,
                              uncleared := m.oiLong == 0 && m.rawBasisLong != 0 ||
                                m.oiShort == 0 && m.rawBasisShort != 0 }
  | .reward, _ => {}

/-- What a successful read returns. -/
def seen (pot : Pot) (x : Inputs (Fin 7)) : Seen :=
  ⟨pot.taken (byteArrayReadU64 x.ix 1) (Rec.Market.readBytes (x.acct PotPayout.mkt).data),
    pot.held (Rec.Market.readBytes (x.acct PotPayout.mkt).data),
    (Rec.Dex.readBytes (x.acct PotPayout.dex).data).decimals,
    (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultBump,
    backingOf pot (Rec.Market.readBytes (x.acct PotPayout.mkt).data)⟩

/-- What the program checks about the accounts, apart from the specs. -/
structure Linked (pot : Pot) (x : Inputs (Fin 7)) : Prop where
  dexIs : (Rec.Market.readBytes (x.acct PotPayout.mkt).data).dex = x.key PotPayout.dex
  keyIs : pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) = x.key PotPayout.auth
  named : pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) ≠ Pubkey.zero
  mintIs : (Rec.Dex.readBytes (x.acct PotPayout.dex).data).quoteMint = x.key PotPayout.mint
  vaultIs : (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultPda = x.key PotPayout.vault
  destLives : (x.acct PotPayout.dest).lamports ≠ 0
  vaultLives : (x.acct PotPayout.vault).lamports ≠ 0
  amount : 0 < (seen pot x).amount

private theorem exists_unit_ok {p : Prop} : (∃ _ : Unit, p) ↔ p := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem read_iff (pot : Pot) (now : UInt64) (x : Inputs (Fin 7)) (v : Seen) :
    (pot.handler now).read.eval x = .ok v ↔ v = seen pot x ∧ Linked pot x := by
  have collect : (pot.handler now).read.eval x = .ok v ↔
      (Rec.Market.readBytes (x.acct PotPayout.mkt).data).dex = x.key PotPayout.dex ∧
      pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) = x.key PotPayout.auth ∧
      pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) ≠ Pubkey.zero ∧
      (Rec.Dex.readBytes (x.acct PotPayout.dex).data).quoteMint = x.key PotPayout.mint ∧
      (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultPda = x.key PotPayout.vault ∧
      (x.acct PotPayout.dest).lamports ≠ 0 ∧ (x.acct PotPayout.vault).lamports ≠ 0 ∧
      0 < (seen pot x).amount ∧ seen pot x = v := by
    cases pot
    all_goals
      simp only [Pot.handler, Impl.PotPayout.crossMarginBuffer, Impl.PotPayout.bankruptcyBuffer, claim, withdraw,
          Query.query_bind,
        Query.query_pure, Query.check_ok, Query.same, Query.byte, Query.word, Query.arg, Query.lamports,
        Query.requireLamports, Query.key_account, Query.key_field, Rec.Market.q.dex, Rec.Market.q.crossMarginBufferAuth,
        Rec.Market.q.bankruptcyBufferAuth, Rec.Market.q.rewardRecipient, Rec.Market.q.crossMarginBuffer,
            Rec.Market.q.bankruptcyBuffer,
        Rec.Market.q.rewardAccrued, Rec.Dex.q.quoteMint,
        Rec.Dex.q.vaultPda, Rec.Dex.q.decimals, Rec.Dex.q.vaultBump, DslPubkeyQuery.keyIsZero, Except.ok.injEq,
        crossMarginBacked, Rec.Market.q.status, Rec.Market.q.totalPosPnl, Rec.Market.q.maxFrontBps,
            Rec.Market.q.realizedPool,
        Rec.Market.q.crossMarginLent, bankruptcyBacked, Rec.Market.q.markPrice, Rec.Market.q.oiLong,
            Rec.Market.q.oiShort,
        Rec.Market.q.minBankruptcyBufferBps, Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, backingOf, maxFront,
        exists_eq_left', exists_and_left, exists_unit_ok, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, beq_iff_eq, seen, Pot.key, Pot.held,
        Pot.taken]
      exact Iff.rfl
  rw [collect]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩
    exact ⟨i.symm, a, b, c, d, e, f, g, h⟩
  · rintro ⟨rfl, ⟨a, b, c, d, e, f, g, h⟩⟩
    exact ⟨a, b, c, d, e, f, g, h, rfl⟩

/-- The rule of the pot for what has to stay. -/
def Rule : Pot → Seen → UInt64 → Prop
  | .crossMarginBuffer, v, rest => (Impl.PotPayout.crossMarginBufferStays v rest).eval = .ok ()
  | .bankruptcyBuffer, v, rest => (Impl.PotPayout.bankruptcyBufferStays v rest).eval = .ok ()
  | .reward, _, _ => True

theorem compute_iff (pot : Pot) (now slot : UInt64) (v : Seen) (rest : UInt64) :
    ((pot.handler now).compute v slot).eval = .ok rest ↔
      v.amount ≤ v.held ∧ Rule pot v (v.held - v.amount) ∧ rest = v.held - v.amount := by
  have pay {a b r : UInt64} : (Scalar.sub a b).eval = .ok r ↔ b ≤ a ∧ a - b = r := succeeds_test
  have test {b : Bool} {e : UInt64} : (Scalar.require b e).eval = .ok () ↔ b = true :=
    succeeds_test.trans (and_iff_left rfl)
  have bind {α β : Type} {a : Scalar α} {f : α → Scalar β} {r : β} :
      (a >>= f).eval = .ok r ↔ ∃ u, a.eval = .ok u ∧ (f u).eval = .ok r := succeeds_bind
  have rule (stays : Seen → UInt64 → Scalar Unit) : (Impl.PotPayout.left stays v).eval = .ok rest ↔
      v.amount ≤ v.held ∧ (stays v (v.held - v.amount)).eval = .ok () ∧ rest = v.held - v.amount := by
    unfold Impl.PotPayout.left
    simp only [bind, exists_unit_ok, pay, test, decide_eq_true_eq]
    exact ⟨fun ⟨a, _, ⟨_, e⟩, _, b, c⟩ => by
        subst e
        exact ⟨a, b, (Except.ok.inj c).symm⟩,
      fun ⟨a, b, c⟩ => ⟨a, _, ⟨a, rfl⟩, (), b, c ▸ rfl⟩⟩

  cases pot
  · exact rule _
  · exact rule _
  · refine (rule Impl.PotPayout.nothingStays).trans ⟨fun ⟨a, _, c⟩ => ⟨a, trivial, c⟩, fun ⟨a, _, c⟩ => ⟨a, rfl, c⟩⟩

/-- The share that may be lent, in a number. -/
private theorem funds_ok (v : Seen) (ins f : UInt64) : (Impl.PotPayout.funds v ins).eval = .ok f ↔
    min (ins.toNat + v.backing.lent.toNat) most * v.backing.lendBps.toNat / 10000 ≤ most ∧
    v.backing.cash.toNat + min ins.toNat (min (ins.toNat + v.backing.lent.toNat) most * v.backing.lendBps.toNat / 10000 - v.backing.lent.toNat)
      ≤ most ∧
    f.toNat = v.backing.cash.toNat +
      min ins.toNat (min (ins.toNat + v.backing.lent.toNat) most * v.backing.lendBps.toNat / 10000 - v.backing.lent.toNat) := by
  have top : (Impl.Settle.most).toNat = 2 ^ 64 - 1 := rfl
  have isMost : most = 2 ^ 64 - 1 := rfl
  have all : (ins + Impl.Settle.least v.backing.lent (Impl.Settle.most - ins)).toNat =
      min (ins.toNat + v.backing.lent.toNat) most := by
    have b := ins.toNat_lt
    have m := Percolator.Core.Proofs.Settle.sub_toNat (a := Impl.Settle.most) (b := ins) (by omega)
    have l := Percolator.Core.Proofs.Settle.least_toNat v.backing.lent (Impl.Settle.most - ins)
    have a := Percolator.Core.Proofs.Settle.add_toNat (a := ins) (b := Impl.Settle.least v.backing.lent (Impl.Settle.most -
        ins)) (by omega)
    omega
  simp only [Impl.PotPayout.funds, Impl.Settle.poolFunds, Scalar.eval_ok_bind]
  constructor
  · rintro ⟨limit, h1, h2⟩
    have e1 := bpsFloor_exact h1
    have e2 := (checkedAdd_exact h2).2.2
    have l := e1.2.1
    rw [all] at l
    rw [Percolator.Core.Proofs.Settle.least_toNat, Percolator.Core.Proofs.Settle.excess_toNat, l] at e2
    have := limit.toNat_lt
    have := f.toNat_lt
    exact ⟨by omega, by omega, e2⟩
  · rintro ⟨fits, sum, value⟩
    generalize share : min (ins.toNat + v.backing.lent.toNat) most * v.backing.lendBps.toNat / 10000 = q at fits sum value
    have small : q < 2 ^ 64 := by omega
    have ql : (UInt64.ofNat q).toNat = q := UInt64.toNat_ofNat_of_lt' small
    have i := Percolator.Core.Proofs.Settle.least_toNat ins (Impl.Settle.excess (UInt64.ofNat q) v.backing.lent)
    rw [Percolator.Core.Proofs.Settle.excess_toNat, ql] at i
    have added := Percolator.Core.Proofs.Settle.add_toNat (a := v.backing.cash)
      (b := Impl.Settle.least ins (Impl.Settle.excess (UInt64.ofNat q) v.backing.lent)) (by have := f.toNat_lt; omega)
    refine ⟨UInt64.ofNat q, (bpsFloor_eval_ok_iff _ _ _).mpr ?_, (checkedAdd_eval_ok_iff ..).mpr
      ⟨by have := f.toNat_lt; omega, UInt64.toNat_inj.mp (by omega), by omega⟩⟩
    rw [all, share]
    exact ⟨small, rfl, ql⟩

/-- What the rule of a pot asks, in the words of the promise. -/
private theorem rule_iff (pot : Pot) (x : Inputs (Fin 7))
    (enough : (seen pot x).amount ≤ (seen pot x).held) (some_ : 0 < (seen pot x).amount.toNat) :
    let m := Rec.Market.readBytes (x.acct PotPayout.mkt).data
    Rule pot (seen pot x) ((seen pot x).held - (seen pot x).amount) ↔
      (m.status ≠ STATUS_RESOLVED → min m.totalPosPnl.toNat (funds m) ≤ funds (pot.take m (seen pot x).amount)) ∧
      (pot = .crossMarginBuffer → Countable m) ∧
      (pot = .bankruptcyBuffer → bankruptcyBufferAsks m ≤ m.bankruptcyBuffer.toNat - (seen pot x).amount.toNat ∧
          openWorth m ≤ most) := by
  intro m
  cases pot with
  | crossMarginBuffer =>
    have test {b : Bool} {e : UInt64} : (Scalar.require b e).eval = .ok () ↔ b = true :=
      succeeds_test.trans (and_iff_left rfl)
    have le : (seen .crossMarginBuffer x).amount.toNat ≤ m.crossMarginBuffer.toNat := UInt64.le_iff_toNat_le.mp enough
    have rest : ((seen .crossMarginBuffer x).held - (seen .crossMarginBuffer x).amount).toNat =
        m.crossMarginBuffer.toNat - (seen .crossMarginBuffer x).amount.toNat :=
      Percolator.Core.Proofs.Settle.sub_toNat (UInt64.le_iff_toNat_le.mp enough)
    have less : (m.crossMarginBuffer - (seen .crossMarginBuffer x).amount).toNat =
        m.crossMarginBuffer.toNat - (seen .crossMarginBuffer x).amount.toNat := rest
    have owed : (seen .crossMarginBuffer x).backing.owed.toNat = if m.status =
        STATUS_RESOLVED then 0 else m.totalPosPnl.toNat := by
      change (if m.status == STATUS_RESOLVED then 0 else m.totalPosPnl : UInt64).toNat = _
      by_cases h : m.status = STATUS_RESOLVED <;> simp [h]
    have bps : (seen .crossMarginBuffer x).backing.lendBps.toNat = m.maxFrontBps.toNat := by
      change m.maxFrontBps.toUInt64.toNat = _
      simp
    have cash : (seen .crossMarginBuffer x).backing.cash = m.realizedPool := rfl
    have lent : (seen .crossMarginBuffer x).backing.lent = m.crossMarginLent := rfl
    have held : (seen .crossMarginBuffer x).held = m.crossMarginBuffer := rfl
    have den : BPS_DEN.toNat = 10000 := rfl
    -- what the market can pay, before and after
    have mono : min ((m.crossMarginBuffer.toNat - (seen .crossMarginBuffer x).amount.toNat) + m.crossMarginLent.toNat)
        most *
          m.maxFrontBps.toNat / 10000 ≤
        min (m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) most * m.maxFrontBps.toNat / 10000 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have now : funds m = m.realizedPool.toNat + min m.crossMarginBuffer.toNat
        (min (m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) most * m.maxFrontBps.toNat / 10000 -
            m.crossMarginLent.toNat) := rfl
    have then_ : funds (Pot.crossMarginBuffer.take m (seen .crossMarginBuffer x).amount) = m.realizedPool.toNat +
        min (m.crossMarginBuffer.toNat - (seen .crossMarginBuffer x).amount.toNat)
          (min ((m.crossMarginBuffer.toNat - (seen .crossMarginBuffer x).amount.toNat) + m.crossMarginLent.toNat) most *
            m.maxFrontBps.toNat / 10000 - m.crossMarginLent.toNat) := by
      change m.realizedPool.toNat + min (m.crossMarginBuffer - (seen .crossMarginBuffer x).amount).toNat
        (min ((m.crossMarginBuffer - (seen .crossMarginBuffer x).amount).toNat + m.crossMarginLent.toNat) most *
          m.maxFrontBps.toNat / 10000 - m.crossMarginLent.toNat) = _
      rw [less]
    change (Impl.PotPayout.crossMarginBufferStays (seen .crossMarginBuffer x) _).eval = .ok () ↔ _
    unfold Impl.PotPayout.crossMarginBufferStays
    simp only [Scalar.eval_ok_bind, funds_ok, test, decide_eq_true_eq, held, bps, cash, lent, Countable, den,
      forall_const, reduceCtorEq, false_implies, and_true]
    constructor
    · rintro ⟨before, ⟨fits, sum, b⟩, after, ⟨-, -, a⟩, stays⟩
      rw [UInt64.le_iff_toNat_le, Percolator.Core.Proofs.Settle.least_toNat, a, b, owed] at stays
      refine ⟨fun open_ => ?_, by omega, fits⟩
      rw [ite_eq_right open_] at stays
      simp only [less] at stays
      rw [now, then_]
      omega
    · rintro ⟨stays, sum, fits⟩
      have lower : min ((m.crossMarginBuffer.toNat - (seen .crossMarginBuffer x).amount.toNat) +
          m.crossMarginLent.toNat) most *
          m.maxFrontBps.toNat / 10000 ≤ most := Nat.le_trans mono fits
      have sum' : m.realizedPool.toNat + min m.crossMarginBuffer.toNat
          (min (m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) most * m.maxFrontBps.toNat / 10000 -
              m.crossMarginLent.toNat)
          ≤ most := now ▸ sum
      have small : m.realizedPool.toNat + min (m.crossMarginBuffer.toNat - (seen .crossMarginBuffer x).amount.toNat)
          (min ((m.crossMarginBuffer.toNat - (seen .crossMarginBuffer x).amount.toNat) + m.crossMarginLent.toNat) most *
            m.maxFrontBps.toNat / 10000 - m.crossMarginLent.toNat) ≤ most := by
        omega
      have top : most < 2 ^ 64 := by decide
      refine ⟨UInt64.ofNat (funds m), ⟨fits, sum', ?_⟩,
        UInt64.ofNat (funds (Pot.crossMarginBuffer.take m (seen .crossMarginBuffer x).amount)),
        ⟨by rw [less]; exact lower, by rw [less]; exact small, ?_⟩, ?_⟩
      · exact UInt64.toNat_ofNat_of_lt' (show funds m < 2 ^ 64 by rw [now]; omega)
      · simp only [less]
        rw [then_]
        exact UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
      · rw [UInt64.le_iff_toNat_le, Percolator.Core.Proofs.Settle.least_toNat, owed,
          UInt64.toNat_ofNat_of_lt' (show funds m < 2 ^ 64 by rw [now]; omega),
          UInt64.toNat_ofNat_of_lt' (show funds (Pot.crossMarginBuffer.take m (seen .crossMarginBuffer x).amount) < 2 ^
              64 by
            rw [then_]; omega)]
        split
        · omega
        · rename_i open_
          exact stays open_
  | bankruptcyBuffer =>
    have rest : ((seen .bankruptcyBuffer x).held - (seen .bankruptcyBuffer x).amount).toNat =
        m.bankruptcyBuffer.toNat - (seen .bankruptcyBuffer x).amount.toNat :=
      Percolator.Core.Proofs.Settle.sub_toNat (UInt64.le_iff_toNat_le.mp enough)
    change (Impl.PotPayout.bankruptcyBufferStays (seen .bankruptcyBuffer x) _).eval = .ok () ↔ _
    have less : ((seen .bankruptcyBuffer x).held - (seen .bankruptcyBuffer x).amount).toNat < m.bankruptcyBuffer.toNat
        := by
      have le : (seen .bankruptcyBuffer x).amount.toNat ≤ m.bankruptcyBuffer.toNat := UInt64.le_iff_toNat_le.mp enough
      rw [rest]
      omega
    have unc : (seen .bankruptcyBuffer x).backing.uncleared = decide (Uncleared m) := by
      change (m.oiLong == 0 && m.rawBasisLong != 0 || m.oiShort == 0 && m.rawBasisShort != 0) = _
      unfold Uncleared
      rw [Bool.eq_iff_iff]
      simp
    rw [Percolator.Core.Proofs.BankruptcyBufferStays.rule_iff (seen .bankruptcyBuffer x) m _ rfl rfl rfl rfl unc less,
        rest]
    exact ⟨fun h => ⟨fun _ => Nat.min_le_right _ _, nofun, fun _ => h⟩, fun h => h.2.2 rfl⟩
  | reward =>
    refine iff_of_true trivial ⟨fun _ => ?_, nofun, nofun⟩
    exact Nat.min_le_right _ _

/-! ### One successful call -/

/-- The store that the pot's handler makes. -/
def written : Pot → UInt64 → LeanSVM.Writes
  | .crossMarginBuffer, v => Rec.Market.set [.crossMarginBuffer v]
  | .bankruptcyBuffer, v => Rec.Market.set [.bankruptcyBuffer v]
  | .reward, v => Rec.Market.set [.rewardAccrued v]

/-- What a successful call did. -/
structure Did (pot : Pot) (d : Call pot) (x : Inputs (Fin 7)) : Prop where
  count : d.metas.length = 7
  distinct : d.Distinct
  long : 9 ≤ d.ix.size
  same : ∀ i, d.key i = x.key i
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  specs : ∀ p ∈ (pot.handler d.c.slot).specs, p.2.Sat x p.1
  linked : Linked pot x
  enough : (seen pot x).amount ≤ (seen pot x).held
  rule : Rule pot (seen pot x) ((seen pot x).held - (seen pot x).amount)
  classic : x.key PotPayout.token = splTokenProgId
  called : ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
    [(x.key PotPayout.vault, true, false), (x.key PotPayout.mint, false, false), (x.key PotPayout.dest, true, false),
      (x.key PotPayout.vault, false, true)]
    (CallRecord.transferCheckedData (seen pot x).amount (seen pot x).decimals)
  paid : Transferred d.c d.committed (x.key PotPayout.mint) (x.key PotPayout.vault) (x.key PotPayout.dest)
    (x.key PotPayout.vault) (seen pot x).amount
  wrote : WroteBut d.c d.committed d.pid
    [(x.key PotPayout.mkt, (written pot ((seen pot x).held - (seen pot x).amount)).words)]
    [x.key PotPayout.vault, x.key PotPayout.dest]

theorem did {pot : Pot} (d : Call pot) (ok : d.ok) : Did pot d d.inputs := by
  have success := ok
  obtain ⟨post, run, accepted⟩ := success
  have mem : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  obtain ⟨count, inner⟩ := exactly_ok d.fits mem
    ((d.at_start pot.routed).symm.trans run) (by decide)
  have long := (Handler.ran_from pot.handler (safe pot _) (bounded pot _) d.fits mem rfl rfl rfl inner).choose_spec
  obtain ⟨_, _, _, _, _, long, -⟩ := long
  have ran := d.ran_routed pot.routed ok
  obtain ⟨n, v, new, saw, sat, read, computed, _, done⟩ := Handler.ran_transfer
    pot.handler (safe pot _) (bounded pot _) (spl := Impl.PotPayout.payment) (when_ := fun _ _ _ => true)
    (fun _ _ _ _ => by cases pot <;> rfl) d.fits (RanCalling.exactly d.fits ran (by decide)).2
    (by decide)
    (fun i => by cases pot <;> exact ⟨show (1 : Fin 7) ≠ _ by decide, show (1 : Fin 7) ≠ _ by decide⟩)
  obtain ⟨rfl, linked⟩ := (read_iff pot _ _ _).mp read
  obtain ⟨enough, rule, rfl⟩ := (compute_iff pot _ _ _ _).mp computed
  obtain ⟨allowed, ⟨made, one, is⟩, token⟩ := done
  have classic : TokenProgramAllowed (d.inputs.key PotPayout.token) := by
    cases pot
    all_goals exact beq_iff_eq.mp allowed
  obtain ⟨-, paid, wrote⟩ := token (by
    cases pot
    all_goals exact classic)
  have called : ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
      [(d.inputs.key PotPayout.vault, true, false), (d.inputs.key PotPayout.mint, false, false),
        (d.inputs.key PotPayout.dest, true, false), (d.inputs.key PotPayout.vault, false, true)]
      (CallRecord.transferCheckedData (seen pot d.inputs).amount (seen pot d.inputs).decimals) :=
    ⟨made, one, by
      cases pot
      all_goals exact classic ▸ is⟩
  have distinct : d.Distinct := by
    have parsed := (HandlerContract.StrictInput.Prefix.of_ok PErr.aliasedAccounts d.fits mem
      (show 7 < 2 ^ 64 by decide) (by unfold Handler.entry at inner; exact inner)).choose_spec.unique
    rwa [List.take_of_length_le (Nat.le_of_eq count)] at parsed
  refine ⟨count, distinct, long, fun i => d.key_eq saw i, saw, sat, linked, enough, rule, classic, called, ?_, ?_⟩
  all_goals cases pot
  all_goals first | exact paid | exact wrote

/-! ### What a successful call leaves -/

private theorem readOnly {pot : Pot} (d : Call pot) (ok : d.ok) {k : Pubkey}
    (no : metaIsWritable d.metas k ≠ true) : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  unfold Chain.acctOrEmpty
  rw [committed, Proofs.Committed.readOnly no]

private theorem vaultWritable {pot : Pot} {d : Call pot} (ok : d.ok) (p : Did pot d d.inputs) :
    metaIsWritable d.metas (d.inputs.key PotPayout.vault) = true ∧
      metaIsWritable d.metas (d.inputs.key PotPayout.dest) = true := by
  have positive := UInt64.lt_iff_toNat_lt.mp p.linked.amount
  change 0 < (seen pot d.inputs).amount.toNat at positive
  have left := p.paid.left
  have arrived := p.paid.arrived
  constructor
  · refine Decidable.byContradiction fun no => ?_
    rw [readOnly d ok no] at left
    omega
  · refine Decidable.byContradiction fun no => ?_
    rw [readOnly d ok no] at arrived
    omega

/-- The market's account and the dex's pass their checks. -/
private theorem records {pot : Pot} {d : Call pot} (p : Did pot d d.inputs) :
    (d.mkt.writable ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker) ∧
      IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ d.auth.signed := by
  have specs := p.specs
  have all : d.auth.signed ∧ IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
      d.mkt.writable ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker := by
    cases pot
    all_goals
      spec_facts [Pot.handler, Impl.PotPayout.crossMarginBuffer, Impl.PotPayout.bankruptcyBuffer, claim, withdraw,
          Rec.Market.account,
        Rec.Market.accountOf, Rec.Dex.account, Rec.Dex.accountOf] at specs
      exact specs
  exact ⟨all.2.2, all.2.1, all.1⟩

theorem exactCount (pot : Pot) : Attempt.Exactly Percolator.Core.program pot.op 7 :=
  Attempt.exactlyOf (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed pot.routed ok)
    (by decide)

theorem amount_eq {pot : Pot} (d : Call pot) : (seen pot d.inputs).amount = d.amount := by
  cases pot
  all_goals rfl

/-- An amount other than 0 is what is taken, from every pot. -/
theorem amount_asked {pot : Pot} (d : Call pot) (some_ : d.asked ≠ 0) : d.amount = d.asked := by
  cases pot with
  | reward => exact ite_eq_right some_
  | _ => rfl

theorem allowedOfOk (pot : Pot) (d : Call pot) (ok : d.ok) : d.Allowed := by
  have p := did d ok
  obtain ⟨⟨writable, market⟩, dex, signed⟩ := records p
  obtain ⟨vault, dest⟩ := vaultWritable ok p
  rw [← p.same] at vault dest
  have keyIs := p.linked.keyIs
  have vaultIs := p.linked.vaultIs
  have mintIs := p.linked.mintIs
  have dexIs := p.linked.dexIs
  have token := p.classic
  rw [← p.same] at keyIs vaultIs mintIs dexIs token
  exact ⟨p.count, p.distinct, p.long, writable, dest, vault, dex, market, dexIs, keyIs, signed, p.linked.named,
    vaultIs.symm, mintIs.symm, token, p.linked.destLives, p.linked.vaultLives, amount_eq d ▸ p.linked.amount,
    amount_eq d ▸ p.enough,
    amount_eq d ▸ ((rule_iff pot d.inputs p.enough (UInt64.lt_iff_toNat_lt.mp p.linked.amount)).mp p.rule).1,
    ((rule_iff pot d.inputs p.enough (UInt64.lt_iff_toNat_lt.mp p.linked.amount)).mp p.rule).2.1,
    amount_eq d ▸ ((rule_iff pot d.inputs p.enough (UInt64.lt_iff_toNat_lt.mp p.linked.amount)).mp p.rule).2.2⟩

theorem onlyIf : OnlyIf := ⟨allowedOfOk, exactCount⟩

/-- The token accounts are no record. -/
private theorem tokenSizes {pot : Pot} {d : Call pot} (p : Did pot d d.inputs) :
    (d.c.acctOrEmpty (d.key PotPayout.vault)).data.size = 165 ∧
      (d.c.acctOrEmpty (d.key PotPayout.dest)).data.size = 165 := by
  have v := p.paid.source.2.1
  have t := p.paid.destination.2.1
  rw [← p.same] at v t
  exact ⟨v, t⟩

private theorem mktFree {pot : Pot} {d : Call pot} (p : Did pot d d.inputs) :
    d.key PotPayout.mkt ∉ [d.inputs.key PotPayout.vault, d.inputs.key PotPayout.dest] := by
  have size : (d.c.acctOrEmpty (d.key PotPayout.mkt)).data.size = Rec.Market.size.toNat := (records p).1.2.2.2.1
  obtain ⟨v, t⟩ := tokenSizes p
  rw [← p.same, ← p.same]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨fun e => by rw [e, v] at size; exact absurd size (by decide),
    fun e => by rw [e, t] at size; exact absurd size (by decide)⟩

theorem onlyThisPotPays : OnlyThisPotPays := by
  intro pot d ok
  have p := did d ok
  have record := (records p).1.2
  have listed := p.wrote
  rw [← p.same] at listed
  have free := mktFree p
  have there : (d.c.acctOrEmpty (d.key PotPayout.mkt)).lamports ≠ 0 := record.1
  have new := d.newData ok listed (i := PotPayout.mkt) (List.mem_singleton_self _) free there Rec.Market.readBytes
  have data := d.onlyData ok listed (i := PotPayout.mkt) (List.mem_singleton_self _) free there Rec.Market.readBytes
  have size : Rec.Market.size.toNat ≤ d.mkt.old.data.size := Nat.le_of_eq record.2.2.1.symm
  have stored : d.mkt.new.data = DslLifecycle.applyWordsBytes d.mkt.old.data
      (written pot ((seen pot d.inputs).held - (seen pot d.inputs).amount)).words := by
    have new : d.mkt.new = _ := new
    rw [new]
    exact TypedRecord.afterWrites_eq _ _
  have after : d.mkt.after = pot.take d.mkt.before d.amount := by
    change Rec.Market.readBytes d.mkt.new.data = _
    rw [stored]
    cases pot
    all_goals exact Rec.Market.readBytes_set d.mkt.old.data _ size
  have marker : byteArrayReadU32 d.mkt.new.data 0 = Rec.Market.marker := by
    rw [stored]
    cases pot
    all_goals exact Rec.Market.set_marker d.mkt.old.data _ size record.2.2.2
  have owner : d.mkt.new.owner = d.mkt.old.owner := congrArg (·.owner) data.2.1
  have lamports : d.mkt.new.lamports = d.mkt.old.lamports := congrArg (·.lamports) data.2.1
  exact ⟨after, data, lamports ▸ record.1, owner.trans record.2.1, data.2.2.trans record.2.2.1, marker⟩

theorem nothingElseChanges : NothingElseChanges := by
  intro pot d ok
  have p := did d ok
  obtain ⟨made, one, is⟩ := p.called
  rw [← p.same, ← p.same, ← p.same, amount_eq] at is
  refine ⟨d.onlyChanges p.wrote (fun q hq => ?_) (fun k hk => ?_), made, one, is⟩
  · rw [List.mem_singleton.mp hq, ← p.same]
    exact .head _
  · rw [← p.same, ← p.same] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    rcases hk with h | h
    · exact .inr (.inr h)
    · exact .inr (.inl h)

theorem tokensArrive : TokensArrive := by
  intro pot d ok
  have p := did d ok
  have paid := p.paid
  have mintIs := p.linked.mintIs
  rw [← p.same] at mintIs
  rw [← p.same, ← p.same, ← p.same, ← mintIs, amount_eq] at paid
  exact paid

/-! ### The money, and what stays true -/

/-- Every account that the call did not write or pay holds what it held. -/
private theorem unchanged {pot : Pot} {d : Call pot} (ok : d.ok) {k : Pubkey}
    (out : k ∉ [d.mkt.key, d.dest.key, d.vault.key]) : d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
  d.after_of_onlyChanges ok (nothingElseChanges pot d ok).1 out

/-- The token accounts keep their size. -/
private theorem tokenSizesAfter {pot : Pot} {d : Call pot} (ok : d.ok)
    (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    (d.after.acctOrEmpty d.vault.key).data.size = 165 ∧ (d.after.acctOrEmpty d.dest.key).data.size = 165 ∧
    (d.c.acctOrEmpty d.vault.key).data.size = 165 ∧ (d.c.acctOrEmpty d.dest.key).data.size = 165 := by
  have moved := d.transferredFunded ok (tokensArrive pot d ok) funded
  exact ⟨moved.sourceBytes.2.1.trans moved.source.2.1, moved.destinationBytes.2.1.trans moved.destination.2.1,
    moved.source.2.1, moved.destination.2.1⟩

/-- The market after the call is the same market of the same dex. -/
private theorem marketAfter {pot : Pot} {d : Call pot} (ok : d.ok) :
    d.after.acctOrEmpty d.mkt.key = d.mkt.new ∧ marketAt d.after d.mkt.key =
      (pot.take d.mkt.before d.amount) ∧
    marketAt d.c d.mkt.key = d.mkt.before ∧
    (∀ dex, MarketOf d.after d.pid dex d.mkt.key ↔ MarketOf d.c d.pid dex d.mkt.key) ∧
    MarketOf d.c d.pid d.dex.key d.mkt.key := by
  obtain ⟨after, only, record⟩ := onlyThisPotPays pot d ok
  have old := (allowedOfOk pot d ok)
  obtain ⟨_, _, _, _, _, _, _, market, dexIs, -⟩ := old
  have now : marketAt d.after d.mkt.key =
      (pot.take d.mkt.before d.amount) := by
    change Rec.Market.readBytes d.mkt.new.data = _
    exact after
  have before : marketAt d.c d.mkt.key = d.mkt.before := by
    rfl
  have sameDex : (pot.take d.mkt.before d.amount).dex = d.mkt.before.dex := by cases pot <;> rfl
  refine ⟨rfl, now, before, fun dex => ?_, ?_⟩
  · unfold MarketOf
    rw [now, before]
    change d.mkt.new.owner = d.pid ∧ d.mkt.new.data.size = Rec.Market.size.toNat ∧
        byteArrayReadU32 d.mkt.new.data 0 = Rec.Market.marker ∧ (pot.take d.mkt.before d.amount).dex = dex ↔
      d.mkt.old.owner = d.pid ∧ d.mkt.old.data.size = Rec.Market.size.toNat ∧
        byteArrayReadU32 d.mkt.old.data 0 = Rec.Market.marker ∧ d.mkt.before.dex = dex
    rw [sameDex, record.2.1, record.2.2.1, record.2.2.2, market.2.1, market.2.2.1, market.2.2.2]
  · unfold MarketOf
    rw [before]
    exact ⟨market.2.1, market.2.2.1, market.2.2.2, dexIs⟩

theorem theMoneyIsThere :
    ∀ (pot : Pot) (d : Call pot), d.ok →
    FundedTransfer d.vault.old d.dest.old d.amount →
    MoneyBooked d.pid d.dex.key d.vault.key [d.mkt.key] d.c d.after ∧
    ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
      MoneyBooked d.pid dex vault [] d.c d.after := by
  intro pot d ok funded
  have moved := d.transferredFunded ok (tokensArrive pot d ok) funded
  obtain ⟨vaultNow, destNow, vaultOld, destOld⟩ := tokenSizesAfter ok funded
  obtain ⟨_, now, before, same, market⟩ := marketAfter ok
  have enough : d.amount ≤ pot.held d.mkt.before := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enough, _, _⟩ := allowedOfOk pot d ok
    exact enough
  have others (dx k : Pubkey) (ne : k ≠ d.mkt.key) : owedBy d.after d.pid dx k = owedBy d.c d.pid dx k := by
    have sized {c : Chain} (size : (c.acctOrEmpty k).data.size = 165) : owedBy c d.pid dx k = 0 :=
      Proofs.Booked.owedBy_size (by rw [size]; decide) (by rw [size]; decide)
    by_cases v : k = d.vault.key
    · subst v
      rw [sized vaultNow, sized vaultOld]
    by_cases t : k = d.dest.key
    · subst t
      rw [sized destNow, sized destOld]
    exact Proofs.Booked.owedBy_same (unchanged ok (by simp [ne, v, t]))
  have paid : d.amount.toNat ≤ (pot.held d.mkt.before).toNat := UInt64.le_iff_toNat_le.mp enough
  have mine : owedBy d.after d.pid d.dex.key d.mkt.key + d.amount.toNat =
      owedBy d.c d.pid d.dex.key d.mkt.key := by
    rw [Proofs.Booked.owedBy_market ((same _).mpr market), Proofs.Booked.owedBy_market market,
      ite_eq_left rfl, ite_eq_left rfl, now, before]
    cases pot
    all_goals
      have less := UInt64.toNat_sub_of_le _ _ enough
      simp only [Pot.take, Pot.held] at less paid ⊢
      omega
  have vaultToken : tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key := by
    rw [Proofs.Booked.tokens_eq (.inl (moved.sourceBytes.1.trans moved.source.1)),
      Proofs.Booked.tokens_eq (.inl moved.source.1)]
    exact moved.left
  refine ⟨⟨?_, fun k out => others _ k (by simpa using out)⟩, fun dex vault otherDex otherVault locked notDest => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · have notMarket : vault ≠ d.mkt.key := fun e => locked.1 (e ▸ market.1)
    have kept := unchanged ok (k := vault) (by simp [notMarket, notDest, otherVault])
    refine ⟨by
      simp only [owedByAll, List.map_nil, List.sum_nil, tokens, kept], fun k _ => ?_⟩
    by_cases here : k = d.mkt.key
    · subst here
      rw [Proofs.Booked.owedBy_market ((same _).mpr market), Proofs.Booked.owedBy_market market,
        ite_eq_right (Ne.symm otherDex), ite_eq_right (Ne.symm otherDex)]
    · exact others dex k here

theorem staysSane (pot : Pot) (d : Call pot) (dex : Pubkey) (ok : d.ok) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  obtain ⟨sums, legs, limits, live⟩ := sane
  obtain ⟨_, now, before, same, market⟩ := marketAfter ok
  have record := (onlyThisPotPays pot d ok)
  have mktSize : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := market.2.1
  have mktSizeNow : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.2.2.1
  -- The token accounts are no market and no portfolio, before or after.
  have tokenSize : ∀ k ∈ [d.dest.key, d.vault.key], (d.c.acctOrEmpty k).data.size = 165 ∧
      ((d.after.acctOrEmpty k).data.size = 165 ∨ (d.after.acctOrEmpty k).data.size = 0) := by
    have p := did d ok
    have v := p.paid.source.2.1
    have t := p.paid.destination.2.1
    have v' := p.paid.sourceBytes.2.1.trans p.paid.source.2.1
    have t' := p.paid.destinationBytes.2.1.trans p.paid.destination.2.1
    rw [← p.same] at v t v' t'
    have either (k : Pubkey) (size : (d.committed.acctOrEmpty k).data.size = 165) :
        (d.after.acctOrEmpty k).data.size = 165 ∨ (d.after.acctOrEmpty k).data.size = 0 := by
      rw [d.after_eq ok]
      cases get : d.committed.accts k with
      | none => exact .inr (by simp [Chain.acctOrEmpty, removeEmptied, get])
      | some a =>
        have here : d.committed.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
        have : (removeEmptied d.c d.committed).accts k = none ∨
            (removeEmptied d.c d.committed).accts k = some a := by
          simp only [removeEmptied, get]
          split
          · exact .inl rfl
          · exact .inr rfl
        rcases this with gone | kept
        · exact .inr (by simp [Chain.acctOrEmpty, gone])
        · exact .inl (by simp only [Chain.acctOrEmpty, kept]; rw [← here]; exact size)
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨t, either _ t'⟩
    · exact ⟨v, either _ v'⟩
  have noRecord (c : Chain) (k : Pubkey) (size : (c.acctOrEmpty k).data.size = 165 ∨
      (c.acctOrEmpty k).data.size = 0) : ¬ MarketOf c d.pid dex k ∧ ¬ PortfolioOf c d.pid dex k := by
    constructor
    · intro m
      rcases size with z | z <;> exact absurd (z.symm.trans m.2.1) (by decide)
    · intro m
      rcases size with z | z <;> exact absurd (z.symm.trans m.2.1) (by decide)
  have apart (k : Pubkey) (ne : k ≠ d.mkt.key) (out : k ∉ [d.dest.key, d.vault.key]) :
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    exact unchanged ok (by simp [ne, out.1, out.2])
  have isMarket (k : Pubkey) : MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := by
    by_cases here : k = d.mkt.key
    · subst here
      exact same dex
    by_cases token : k ∈ [d.dest.key, d.vault.key]
    · obtain ⟨old, new⟩ := tokenSize k token
      exact ⟨fun m => absurd m (noRecord _ _ new).1, fun m => absurd m (noRecord _ _ (.inl old)).1⟩
    unfold MarketOf marketAt
    rw [apart k here token]
  have portfolio (k : Pubkey) (is : PortfolioOf d.after d.pid dex k ∨ PortfolioOf d.c d.pid dex k) :
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
    have ne : k ≠ d.mkt.key := by
      rintro rfl
      rcases is with p | p
      · exact absurd (mktSizeNow.symm.trans p.2.1) (by decide)
      · exact absurd (mktSize.symm.trans p.2.1) (by decide)
    have out : k ∉ [d.dest.key, d.vault.key] := by
      intro token
      obtain ⟨old, new⟩ := tokenSize k token
      rcases is with p | p
      · exact (noRecord _ _ new).2 p
      · exact (noRecord _ _ (.inl old)).2 p
    exact apart k ne out
  have isPortfolio (k : Pubkey) : PortfolioOf d.after d.pid dex k ↔ PortfolioOf d.c d.pid dex k := by
    constructor <;> intro h
    · have e := portfolio k (.inl h)
      unfold PortfolioOf portfolioAt at h ⊢
      rwa [e] at h
    · have e := portfolio k (.inr h)
      unfold PortfolioOf portfolioAt at h ⊢
      rwa [e]
  -- Of a market only the pot changes, and no condition speaks of it.
  have recs (k : Pubkey) (is : MarketOf d.c d.pid dex k) : ∃ crossMarginBuffer bankruptcyBuffer reward,
      marketAt d.after k =
        { marketAt d.c k with crossMarginBuffer := crossMarginBuffer,
                              bankruptcyBuffer := bankruptcyBuffer, rewardAccrued := reward } := by
    by_cases here : k = d.mkt.key
    · subst here
      rw [now, before]
      cases pot
      all_goals exact ⟨_, _, _, rfl⟩
    have out : k ∉ [d.dest.key, d.vault.key] := fun token =>
      (noRecord _ _ (.inl (tokenSize k token).1)).1 is
    refine ⟨(marketAt d.c k).crossMarginBuffer, (marketAt d.c k).bankruptcyBuffer, (marketAt d.c k).rewardAccrued, ?_⟩
    unfold marketAt
    rw [apart k here out]
  have positionsSame (p : Pubkey) (is : PortfolioOf d.c d.pid dex p) : positions d.after p = positions d.c p := by
    unfold positions
    rw [portfolio p (.inr is)]
  refine ⟨fun ps once all k isK => ?_, fun p isP => ?_, fun k isK => ?_, fun k is => ?_⟩
  · have allOld : ∀ p ∈ ps, PortfolioOf d.c d.pid dex p := fun p hp => (isPortfolio p).mp (all p hp)
    have old := (isMarket k).mp isK
    obtain ⟨_, _, _, eq⟩ := recs k old
    have held (f : Rec.Leg → Nat) : heldIn d.after ps k f = heldIn d.c ps k f := by
      unfold heldIn
      exact congrArg List.sum (List.map_congr_left fun p hp => by rw [positionsSame p (allOld p hp)])
    simp only [eq, held]
    exact sums ps once allOld k old
  · have old := (isPortfolio p).mp isP
    obtain ⟨exact_, zero, nodup, each⟩ := legs p old
    rw [positionsSame p old, portfolio p (.inr old)]
    refine ⟨exact_, zero, nodup, fun l hl => ?_⟩
    obtain ⟨isL, id, held, side, flat, open_⟩ := each l hl
    obtain ⟨_, _, _, eq⟩ := recs l.market isL
    refine ⟨(isMarket l.market).mpr isL, ?_, held, side, flat, ?_⟩
    · rw [eq]
      exact id
    · rw [eq]
      exact open_
  · have old := (isMarket k).mp isK
    obtain ⟨_, _, _, eq⟩ := recs k old
    rw [eq]
    exact ⟨(limits k old).1, Nat.le_trans (limits k old).2 (Percolator.DexSol.later d ok)⟩
  · rcases is with ⟨eDex, isDex⟩ | m | p
    · have ne : k ≠ d.mkt.key := ne_dex_size isDex mktSizeNow (by decide)
      have out : k ∉ [d.dest.key, d.vault.key] := fun token =>
        (tokenSize k token).2.elim (fun z => ne_dex_size isDex z (by decide) rfl)
          fun z => ne_dex_size isDex z (by decide) rfl
      exact dex_rich (live k) eDex isDex (apart k ne out)
    · have old := (isMarket k).mp m
      by_cases here : k = d.mkt.key
      · subst here
        have kept : (d.after.acctOrEmpty d.mkt.key).lamports = (d.c.acctOrEmpty d.mkt.key).lamports :=
          congrArg (·.lamports) record.2.1.2.1
        rw [kept]
        exact live _ (.inr (.inl old))
      have out : k ∉ [d.dest.key, d.vault.key] := fun token =>
        (noRecord _ _ (.inl (tokenSize k token).1)).1 old
      rw [apart k here out]
      exact live k (.inr (.inl old))
    · have old := (isPortfolio k).mp p
      rw [portfolio k (.inr old)]
      exact live k (.inr (.inr old))

/-! ### It works -/

open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedCpiHandler

theorem works : Works := by
  intro pot d allowed ready S
  have facts := allowed
  obtain ⟨seven, distinct, long, mktW, destW, vaultW, dex, market, dexIs, keyIs, signed, named, vaultIs, mintIs,
    token, destLives, vaultLives, positive, enough, stays, countable, floor⟩ := facts
  have seven' : d.metas.length = 7 := seven
  have count : 7 ≤ d.metas.length := Nat.le_of_eq seven'.symm
  have unique : ((d.metas.take 7).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq seven')]
    exact distinct
  have specs : ∀ p ∈ (pot.handler d.c.slot).specs, p.2.Sat d.inputs p.1 := by
    have all : d.auth.signed ∧ IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
        d.mkt.writable ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker := ⟨signed, dex, mktW, market⟩
    cases pot
    all_goals
      spec_facts [Pot.handler, Impl.PotPayout.crossMarginBuffer, Impl.PotPayout.bankruptcyBuffer, claim, withdraw,
          Rec.Market.account,
        Rec.Market.accountOf, Rec.Dex.account, Rec.Dex.accountOf]
      exact all
  have linked : Linked pot d.inputs :=
    ⟨dexIs, keyIs, named, mintIs.symm, vaultIs.symm, destLives, vaultLives, amount_eq d ▸ positive⟩
  have read := (read_iff pot d.c.slot d.inputs _).mpr ⟨rfl, linked⟩
  have held : (seen pot d.inputs).amount ≤ (seen pot d.inputs).held := (amount_eq d).symm ▸ enough
  have computed := (compute_iff pot d.c.slot d.c.slot (seen pot d.inputs) _).mpr
    ⟨held, (rule_iff pot d.inputs held (by
      change 0 < (seen pot d.inputs).amount.toNat
      exact (amount_eq d).symm ▸ UInt64.lt_iff_toNat_lt.mp positive)).mpr
      ⟨(amount_eq d).symm ▸ stays, countable, (amount_eq d).symm ▸ floor⟩, rfl⟩
  obtain ⟨-, -, -, post, -, -, -, run, -, -, -, -, -, accepted⟩ :=
      Handler.works pot.handler (safe pot _) (bounded pot _)
    (dupErr := PErr.aliasedAccounts)
    (Deployment.anyone d.pid (Handler.entry pot.handler getClockSlot PErr.aliasedAccounts) (fun _ => False)
      fun _ => False)
    (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun _ _ => .inl ⟨trivial, id⟩) d.fits count unique long specs
    (fun _ hp => by cases pot <;> nomatch hp)
    read computed
    (fun s at_ => by
      let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
      have whole : StrictInput.Prefix 7 d.c d.metas d.sg d.ix d.pid := ⟨d.fits, unique⟩
      have full (i : Fin 7) : b.nonDup (prefixIndex 7 count i) = true := whole.full _ i.isLt
      have differ (i j : Fin 7) (ne : i ≠ j) : prefixIndex 7 count i ≠ prefixIndex 7 count j :=
        fun same => ne (Fin.ext (show i.val = j.val from Fin.mk.inj same))
      have clean (i : Fin 7) (ne : i ≠ PotPayout.mkt) :
          prefixIndex 7 count i ∉ slotsListN 1 fun j => prefixIndex 7 count ((pot.handler d.c.slot).targets j) := by
        intro member
        obtain ⟨j, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
        have target : (pot.handler d.c.slot).targets j = PotPayout.mkt := by
          rw [Subsingleton.elim j 0]
          cases pot <;> rfl
        rw [target] at same
        exact differ _ _ ne same.symm
      obtain ⟨transfer, offCurve, address⟩ := ready
      obtain ⟨done, sent⟩ := Proofs.VaultPays.pays b (token := prefixIndex 7 count PotPayout.token)
        (src := prefixIndex 7 count PotPayout.vault) (mint := prefixIndex 7 count PotPayout.mint)
        (dst := prefixIndex 7 count PotPayout.dest) (seed := prefixIndex 7 count PotPayout.dex)
        (amount := d.amount) (decimals := d.dex.before.decimals) (bump := d.dex.before.vaultBump)
        (tag := TAG_DEX_VAULT)
        (fun mem inv known => by
          rw [at_.handler]
          exact d.policy.1 mem inv known)
        at_.memory at_.caller at_.privileges at_.lens
        (by
          rw [at_.allocated]
          decide) at_.baseline
        (by
          rw [at_.linked]
          exact d.unlinked.1)
        (by
          rw [at_.stack]
          decide)
        (by
          rw [at_.stack]
          decide)
        (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
          exact ⟨full _, full _, full _, full _, full _⟩)
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          exact ⟨⟨differ _ _ (by decide), differ _ _ (by decide)⟩,
            differ _ _ (by decide)⟩)
        (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
          exact ⟨clean _ (by decide), clean _ (by decide),
            clean _ (by decide)⟩)
        vaultW destW token transfer address offCurve
      have key : accKey s (b.slotPtr (prefixIndex 7 count PotPayout.token)) = splTokenProgId :=
        (DslSplForward.slot_key_mid b (full _) at_.memory).trans token
      have slot (i : Fin 7) : (trailingCursor (canonical d.fits d.pid) (prefixIndex 7 count) 7).slot i =
          S.slots.slotPtr i.val := rfl
      have named' : accKey s ((trailingCursor (canonical d.fits d.pid) (prefixIndex 7 count) 7).slot
          Impl.PotPayout.payment.tokProg) = splTokenProgId := by
        cases pot
        all_goals exact (congrArg (accKey s) (slot PotPayout.token)).trans key
      refine ⟨done, ?_⟩
      have run : Impl.PotPayout.payment.run (seen pot d.inputs) ((seen pot d.inputs).held - (seen pot d.inputs).amount)
          (trailingCursor (canonical d.fits d.pid) (prefixIndex 7 count) 7) s = .ok () done := by
        refine (SplTransferCall.run_token _ named').trans ?_
        rw [← amount_eq d] at sent
        cases pot
        all_goals
          dsimp only [SplTransferCall.send, Impl.PotPayout.payment]
          simp only [slot]
          exact sent
      refine ⟨by cases pot <;> exact run, ?_⟩
      exact (at_.synced_transfer Impl.PotPayout.payment (b := b) (idx := prefixIndex 7 count) full run).1.endAccepted)
  have entered : Percolator.Core.program ACC_MEM_LO d.start = .ok () post := by
    refine (d.at_start pot.routed).trans ?_
    rw [exactly_run d.fits (show d.start.mem = _ from rfl) (show 7 < 2 ^ 64 by decide),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact run
  exact ⟨post, entered, accepted⟩

end Percolator.Core.Audit.PotPayout
