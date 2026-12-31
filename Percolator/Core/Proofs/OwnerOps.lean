import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Proofs.Records
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.Words
import Percolator.Core.Proofs.Program

/-!
# Percolator.Core.Proofs.OwnerOps

Proofs of `Percolator.Core.Audit.OwnerOps`: Ops 22, 19 and 26.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.OwnerOps
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.SetMatcher Percolator.Core.Impl.ClosePortfolio Percolator.Core.Impl.CloseMarket

/-- `exists_const` as an equation. As an `Iff`, `simp` adds a helper lemma that the hygiene audit rejects. -/
theorem _root_.Percolator.Core.exists_unused {α : Type} [Nonempty α] (p : Prop) : (∃ _ : α, p) = p :=
  propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨Classical.ofNonempty, h⟩⟩

/-- lean-svm's `query_ok` with `exists_unused` in place of `exists_const`. -/
local macro "reads_ok" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.ixLen, Query.lamports, Query.same,
    Query.byte, Query.tag, Query.word, Query.argByteAt, Query.argAt, Query.key_program, Query.key_account,
    Query.key_owner, Query.key_field, Except.ok.injEq, exists_eq_left, exists_eq_left', exists_and_left,
    Percolator.Core.exists_unused, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
        $defs,*] $(loc)?)

/-! ### The entries run the handlers -/

theorem matcherEntry_eq : setMatcherEntry =
    exactly SetMatcher.count (Handler.entry setMatcher LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 3 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_matcher : Attempt.Routes Percolator.Core.program IxOp.setPortfolioMatcher
    (exactly SetMatcher.count (Handler.entry setMatcher LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  matcherEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem portfolioEntry_eq : closePortfolioEntry =
    exactly ClosePortfolio.count (Handler.entry closePortfolio LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_portfolio : Attempt.Routes Percolator.Core.program IxOp.closeAccount
    (exactly ClosePortfolio.count (Handler.entry closePortfolio LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  portfolioEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem marketEntry_eq : closeMarketEntry =
    exactly CloseMarket.count (Handler.entry closeMarket LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_market : Attempt.Routes Percolator.Core.program IxOp.closeMarket
    (exactly CloseMarket.count (Handler.entry closeMarket LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  marketEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

/-! ### Op 22 -/

theorem matcher_safe (now : UInt64) : (setMatcher now).toUpdateN.Safe := by
  refine (setMatcher now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Portfolio.set_fits _ _ (by decide)

theorem matcher_bounded (now : UInt64) : (setMatcher now).toUpdateN.Bounded := by
  refine (setMatcher now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [setMatcher, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 904 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct SetMatcher.pfl).data.size = 904 :=
      (sat _ (List.Mem.head _)).exactSize 904 rfl
    simp only [setMatcher]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct SetMatcher.pfl).data.size).toNat
      rw [held]
      decide

theorem matcher_meets_iff (d : Matcher) : d.Meets (setMatcher d.c.slot) ↔
    d.metas.length = 3 ∧ d.Distinct ∧
    (d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.owner.signed) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.owner = d.owner.key := by
  have specs : (∀ p ∈ (setMatcher d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.owner.signed := by
    spec_facts [setMatcher, Rec.Portfolio.accountOf]
    exact and_assoc
  have reads : (∃ v, (setMatcher d.c.slot).read.eval d.inputs = .ok v) ↔
      UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.owner = d.owner.key := by
    simp only [setMatcher]
    reads_ok [Rec.Portfolio.q.owner, LeanSVM.Verify.DslPubkeyQuery.readKey]
    exact ⟨fun ⟨len, owner, _⟩ => ⟨len, owner⟩, fun ⟨len, owner⟩ => ⟨len, owner, _, rfl⟩⟩
  constructor
  · rintro ⟨count, distinct, sat, v, _, read, done⟩
    exact ⟨count, distinct, specs.mp sat, reads.mp ⟨v, read⟩⟩
  · rintro ⟨count, distinct, sat, rest⟩
    obtain ⟨v, read⟩ := reads.mpr rest
    exact ⟨count, distinct, specs.mpr sat, v, (), read, rfl⟩

/-- A successful call met the handler. -/
theorem matcher_met (d : Matcher) (ok : d.ok) : d.Meets (setMatcher d.c.slot) :=
  d.met_routed setMatcher routes_matcher (matcher_safe _) (matcher_bounded _) ok

theorem matcher_onlyIf : Matcher.OnlyIf := by
  intro d ok
  obtain ⟨count, distinct, ⟨writable, record, signed⟩, len, owner⟩ := (matcher_meets_iff d).mp (matcher_met d ok)
  exact ⟨count, distinct, (d.ix_size_iff 1 (by decide)).mp len, writable, signed, record, owner⟩

theorem matcher_works : Matcher.Works := by
  intro d ⟨count, distinct, one, writable, signed, record, owner⟩
  refine d.meets_routed setMatcher routes_matcher (matcher_safe _) (matcher_bounded _) (fun _ _ _ => rfl)
    (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) ?_
  exact (matcher_meets_iff d).mpr
    ⟨count, distinct, ⟨writable, record, signed⟩, (d.ix_size_iff 1 (by decide)).mpr one, owner⟩

theorem matcher_effect : Matcher.Effect := by
  intro d ok
  have met := matcher_met d ok
  obtain ⟨_, _, ⟨_, record, _⟩, _, _⟩ := (matcher_meets_iff d).mp met
  have ran := d.ran_routed routes_matcher ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, saw, _, read, _, _, _, wrote⟩ := Handler.ran_quiet setMatcher (matcher_safe _)
    (matcher_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 3 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key SetMatcher.pfl =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 3 count) 3).key SetMatcher.pfl := key _
  have value : v = d.ctx.key := by
    have third : d.ctx.key = (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 3 count) 3).key SetMatcher.ctx :=
      key _
    simp only [setMatcher] at read
    reads_ok [Rec.Portfolio.q.owner, LeanSVM.Verify.DslPubkeyQuery.readKey] at read
    obtain ⟨_, _, _, same⟩ := read
    rw [third]
  obtain ⟨live, owned, size, marker⟩ := record
  have size' : d.pfl.old.data.size = 904 := size
  have big : 136 ≤ d.pfl.old.data.size := by omega
  have listed : (d.key SetMatcher.pfl, (Rec.Portfolio.set [.matcherCtx v]).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 3 count) 3).key
          ((setMatcher d.c.slot).targets i), ((setMatcher d.c.slot).fields i v d.c.slot new).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Portfolio.readBytes
  have newData : d.pfl.new.data =
      DslLifecycle.applyWordsBytes d.pfl.old.data (Rec.Portfolio.set [.matcherCtx v]).words :=
    (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  refine ⟨?_, fun j small => ?_, ?_, ?_, ?_⟩
  · change Rec.Portfolio.readBytes d.pfl.new.data = _
    rw [newData, Rec.Portfolio.readBytes_set d.pfl.old.data _ big, value]
    rfl
  · have j8 : j < 256 := Nat.lt_trans small (by decide)
    rw [Percolator.Core.Proofs.Words.positionIn_at _ j8, Percolator.Core.Proofs.Words.positionIn_at _ j8, newData]
    refine Rec.Leg.readBytesAt_outside _ _ _ ?_ (Rec.Portfolio.set_miss _ _ _ ?_)
    all_goals
      have : j < 8 := small
      revert this
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => intro _; decide
      | _ + 8 => omega
  · exact d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Portfolio.readBytes
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change d.pfl.new.lamports ≠ 0
      rw [data]
      exact live
    · rw [data]
      exact owned
    · rw [newData, DslLifecycle.applyWordsBytes_size]
      exact size
    · rw [newData]
      exact Rec.Portfolio.set_marker _ _ big marker
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key SetMatcher.pfl]
    rw [target]
    exact List.mem_singleton.mpr rfl

/-! ### Closing -/

/-- What an account owes depends on its owner and its data only. -/
theorem owedBy_congr {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : owedBy c' pid dex k = owedBy c pid dex k := by
  unfold owedBy MarketOf PortfolioOf marketAt portfolioAt
  simp only [owner, data]
  rfl

/-- A closed account holds no data and belongs to the System program, also when the transaction has ended. -/
theorem gone {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) (k : Pubkey)
    (size : (d.committed.acctOrEmpty k).data.size = 0) (owner : (d.committed.acctOrEmpty k).owner = systemProgId) :
    (d.after.acctOrEmpty k).data.size = 0 ∧ (d.after.acctOrEmpty k).owner = systemProgId := by
  have size : ∀ a, d.committed.accts k = some a → a.data.size = 0 ∧ a.owner = systemProgId := fun a get => by
    simp only [Chain.acctOrEmpty, get] at size owner
    exact ⟨size, owner⟩
  have either : (removeEmptied d.c d.committed).accts k = none ∨
      (removeEmptied d.c d.committed).accts k = d.committed.accts k := by
    unfold removeEmptied
    cases get : d.committed.accts k with
    | none => simp [get]
    | some a =>
      simp only [get]
      split
      · exact .inl rfl
      · exact .inr rfl
  rw [d.after_eq ok]
  unfold Chain.acctOrEmpty
  rcases either with gone | kept
  · simp only [gone]
    exact ⟨rfl, rfl⟩
  · rw [kept]
    cases get : d.committed.accts k with
    | none => exact ⟨rfl, rfl⟩
    | some a => exact size a get

theorem tokens_congr {c c' : Chain} {k : Pubkey} (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : tokens c' k = tokens c k := by
  unfold tokens ChainAcct.splAmount
  simp only [owner, data]

/-- Closing an account that owedBy no money, with its lamports going to `e`, keeps the money where it is. -/
theorem balanced_close {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {t e : Pubkey} (only : d.OnlyChanges [t, e])
    (paid : d.after.acctOrEmpty e = { d.c.acctOrEmpty e with lamports := (d.after.acctOrEmpty e).lamports })
    (size : (d.committed.acctOrEmpty t).data.size = 0) (owner : (d.committed.acctOrEmpty t).owner = systemProgId)
        (nothing : ∀ dex, owedBy d.c d.pid dex t = 0) (dex vault : Pubkey) (apart : vault ≠ t) :
    MoneyBooked d.pid dex vault [t] d.c d.after := by
  have closed := gone d ok t size owner
  have after_t : owedBy d.after d.pid dex t = 0 := by
    have m : ¬ MarketOf d.after d.pid dex t := fun h => by
      have := h.2.1
      rw [closed.1] at this
      exact absurd this (by decide)
    have p : ¬ PortfolioOf d.after d.pid dex t := fun h => by
      have := h.2.1
      rw [closed.1] at this
      exact absurd this (by decide)
    unfold owedBy
    rw [ite_eq_right m, ite_eq_right p]
  have other : ∀ k, k ≠ t → (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner ∧
      (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data := by
    intro k ne
    by_cases dest : k = e
    · rw [dest, paid]
      exact ⟨rfl, rfl⟩
    · rw [d.after_of_onlyChanges ok only (by simp [ne, dest])]
      exact ⟨rfl, rfl⟩
  have token : tokens d.after vault = tokens d.c vault :=
    tokens_congr (other vault apart).1 (other vault apart).2
  refine ⟨?_, fun k out => ?_⟩
  · simp [owedByAll, after_t, nothing, token]
  · have ne : k ≠ t := by simpa using out
    exact owedBy_congr (other k ne).1 (other k ne).2

/-! ### Op 19 -/

theorem portfolio_safe (now : UInt64) : (closePortfolioBase now).toUpdateN.Safe := by
  refine (closePortfolioBase now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  cases hf

theorem portfolio_bounded (now : UInt64) : (closePortfolioBase now).toUpdateN.Bounded := by
  refine (closePortfolioBase now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [closePortfolioBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 904 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct ClosePortfolio.pfl).data.size = 904 :=
      (sat _ (List.Mem.head _)).exactSize 904 rfl
    simp only [closePortfolioBase, noPlaceTaken]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct ClosePortfolio.pfl).data.size).toNat
      rw [held]
      decide

theorem places_iff (data : ByteArray) : (∀ j < MAX_LEGS.toNat, (positionIn data j).active = 0) ↔
    (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff 0)).active = 0 ∧
    (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff 1)).active = 0 ∧
    (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff 2)).active = 0 ∧
    (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff 3)).active = 0 ∧
    (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff 4)).active = 0 ∧
    (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff 5)).active = 0 ∧
    (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff 6)).active = 0 ∧
    (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff 7)).active = 0 := by
  have at_ (j : Nat) (small : j < 256) := Percolator.Core.Proofs.Words.positionIn_at data small
  constructor
  · intro h
    have get (j : Nat) (small : j < 8) : (Rec.Leg.readBytesAt data (Rec.Portfolio.placeOff (UInt64.ofNat j))).active =
        0 := by
      rw [← at_ j (Nat.lt_trans small (by decide))]
      exact h j small
    exact ⟨get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide), get 4 (by decide),
      get 5 (by decide), get 6 (by decide), get 7 (by decide)⟩
  · intro ⟨a, b, c, d, e, f, g, h⟩ j small
    have small : j < 8 := small
    rw [at_ j (Nat.lt_trans small (by decide))]
    match j, small with
    | 0, _ => exact a
    | 1, _ => exact b
    | 2, _ => exact c
    | 3, _ => exact d
    | 4, _ => exact e
    | 5, _ => exact f
    | 6, _ => exact g
    | 7, _ => exact h

theorem portfolio_meets_iff (d : ClosePfl) : d.Meets (closePortfolioBase d.c.slot) ↔
    d.metas.length = 2 ∧ d.Distinct ∧
    (d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.owner.writable ∧ d.owner.signed) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.owner = d.owner.key ∧
    (d.pfl.before.capital = 0 ∧ d.pfl.before.totalLockedMm = 0 ∧ d.pfl.before.totalMm = 0 ∧
      d.pfl.before.totalIm = 0) ∧ (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) := by
  have specs : (∀ p ∈ (closePortfolioBase d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.owner.writable ∧ d.owner.signed := by
    spec_facts [closePortfolioBase, Rec.Portfolio.accountOf]
    exact and_assoc
  have reads : (closePortfolioBase d.c.slot).read.eval d.inputs = .ok () ↔
      UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.owner = d.owner.key ∧
      (d.pfl.before.capital = 0 ∧ d.pfl.before.totalLockedMm = 0 ∧ d.pfl.before.totalMm = 0 ∧
        d.pfl.before.totalIm = 0) ∧ (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) := by
    rw [places_iff]
    simp only [closePortfolioBase, noPlaceTaken]
    reads_ok [Rec.Portfolio.q.owner, Rec.Portfolio.eval_q.capital, Rec.Portfolio.eval_q.totalLockedMm,
      Rec.Portfolio.eval_q.totalMm, Rec.Portfolio.eval_q.totalIm, Rec.Leg.eval_qAt.active]
    simp only [and_assoc]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, _, read, done⟩
    exact ⟨count, distinct, specs.mp sat, reads.mp read⟩
  · rintro ⟨count, distinct, sat, rest⟩
    exact ⟨count, distinct, specs.mpr sat, (), (), reads.mpr rest, rfl⟩

theorem portfolio_met (d : ClosePfl) (ok : d.ok) : d.Meets (closePortfolioBase d.c.slot) ∧
    (d.c.acctOrEmpty (d.key ClosePortfolio.owner)).lamports.toNat +
      (d.c.acctOrEmpty (d.key ClosePortfolio.pfl)).lamports.toNat < 2 ^ 64 :=
  d.met_closes_routed closePortfolioBase 0 ClosePortfolio.owner routes_portfolio (portfolio_safe _)
    (portfolio_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩) ok

theorem portfolio_onlyIf : ClosePfl.OnlyIf := by
  intro d ok
  obtain ⟨meets, room⟩ := portfolio_met d ok
  obtain ⟨count, distinct, ⟨wp, record, wo, signed⟩, len, owner, ⟨cap, locked, mm, im⟩, places⟩ :=
    (portfolio_meets_iff d).mp meets
  exact ⟨count, distinct, (d.ix_size_iff 1 (by decide)).mp len, wp, wo, signed, record, owner, cap, locked, mm, im,
    places, room⟩

theorem portfolio_works : ClosePfl.Works := by
  intro d ⟨count, distinct, one, wp, wo, signed, record, owner, cap, locked, mm, im, places, room⟩
  exact d.meets_closes_routed closePortfolioBase 0 ClosePortfolio.owner routes_portfolio (portfolio_safe _)
    (portfolio_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩)
    (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide)
    ((portfolio_meets_iff d).mpr ⟨count, distinct, ⟨wp, record, wo, signed⟩,
      (d.ix_size_iff 1 (by decide)).mpr one, owner, ⟨cap, locked, mm, im⟩, places⟩) room

/-- What a successful close left. -/
theorem portfolio_closed (d : ClosePfl) (ok : d.ok) :
    d.pfl.Closed ∧ d.after.acctOrEmpty d.owner.key =
      { d.c.acctOrEmpty d.owner.key with lamports := (d.after.acctOrEmpty d.owner.key).lamports } ∧
    (d.after.acctOrEmpty d.owner.key).lamports.toNat =
      (d.c.acctOrEmpty d.owner.key).lamports.toNat + (d.c.acctOrEmpty d.pfl.key).lamports.toNat ∧
    d.OnlyChanges [d.pfl.key, d.owner.key] := by
  obtain ⟨_, _, ⟨_, record, _⟩, _⟩ := (portfolio_meets_iff d).mp (portfolio_met d ok).1
  have ran := d.ran_routed routes_portfolio ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨closed, paid, sum, only, _⟩ := Handler.closes_effect closePortfolioBase 0 ClosePortfolio.owner
    d (portfolio_safe d.c.slot) (portfolio_bounded d.c.slot) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by change (0 : Fin 2) ≠ 1; decide)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => record.1) ok ran (show 2 < 2 ^ 64 by decide)
  exact ⟨closed _, paid, sum, only⟩

theorem portfolio_effect : ClosePfl.Effect := by
  intro d ok
  obtain ⟨closed, paid, sum, only⟩ := portfolio_closed d ok
  exact ⟨closed, sum, paid, only⟩

theorem portfolio_money :
    ∀ d : ClosePfl, d.ok →
    ∀ dex vault, vault ≠ d.pfl.key → MoneyBooked d.pid dex vault [d.pfl.key] d.c d.after := by
  intro d ok dex vault apart
  obtain ⟨closed, paid, _, only⟩ := portfolio_closed d ok
  obtain ⟨_, _, ⟨_, record, _⟩, _, _, ⟨capital, locked, _⟩, _⟩ :=
    (portfolio_meets_iff d).mp (portfolio_met d ok).1
  obtain ⟨_, _, size, _⟩ := record
  have size' : (d.c.acctOrEmpty d.pfl.key).data.size = 904 := size
  refine balanced_close d ok only paid closed.2.1 closed.2.2 (fun dex => ?_) dex vault apart
  have m : ¬ MarketOf d.c d.pid dex d.pfl.key := fun h => by
    have := h.2.1
    rw [size'] at this
    exact absurd this (by decide)
  unfold owedBy
  rw [ite_eq_right m]
  split
  · change (d.pfl.before.capital.toNat + d.pfl.before.totalLockedMm.toNat) = 0
    rw [capital, locked]
    rfl
  · rfl

/-! ### Op 26 -/

theorem market_safe (now : UInt64) : (closeMarketBase now).toUpdateN.Safe := by
  refine (closeMarketBase now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Market.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  cases hf

theorem market_bounded (now : UInt64) : (closeMarketBase now).toUpdateN.Bounded := by
  refine (closeMarketBase now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [closeMarketBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct CloseMarket.mkt).data.size = Rec.Market.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [closeMarketBase]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseMarket.mkt).data.size).toNat
      rw [held]
      decide

theorem market_meets_iff (d : CloseMkt) : d.Meets (closeMarketBase d.c.slot) ↔
    d.metas.length = 2 ∧ d.Distinct ∧ (d.mkt.writable ∧ MarketAt d.mkt.old d.pid ∧ d.dest.writable) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.mkt.before.status = STATUS_RESOLVED ∧
    d.mkt.before.rentTo = d.dest.key ∧ (d.mkt.before.activeLegs = 0 ∧ d.mkt.before.totalPosPnl = 0 ∧
        d.mkt.before.realizedPool = 0 ∧
      d.mkt.before.crossMarginBuffer = 0 ∧ d.mkt.before.bankruptcyBuffer = 0 ∧ d.mkt.before.rewardAccrued = 0) := by
  have specs : (∀ p ∈ (closeMarketBase d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.mkt.writable ∧ MarketAt d.mkt.old d.pid ∧ d.dest.writable := by
    spec_facts [closeMarketBase, Rec.Market.account, Rec.Market.accountOf]
    exact and_assoc
  have reads : (closeMarketBase d.c.slot).read.eval d.inputs = .ok () ↔
      UInt64.ofNat d.ix.size = 1 ∧ d.mkt.before.status = STATUS_RESOLVED ∧
      d.mkt.before.rentTo = d.dest.key ∧ (d.mkt.before.activeLegs = 0 ∧ d.mkt.before.totalPosPnl = 0 ∧
          d.mkt.before.realizedPool = 0 ∧
        d.mkt.before.crossMarginBuffer = 0 ∧ d.mkt.before.bankruptcyBuffer = 0 ∧ d.mkt.before.rewardAccrued = 0) := by
    simp only [closeMarketBase]
    reads_ok [Rec.Market.eval_q.status, Rec.Market.eval_q.activeLegs, Rec.Market.eval_q.totalPosPnl,
      Rec.Market.eval_q.realizedPool, Rec.Market.eval_q.crossMarginBuffer, Rec.Market.eval_q.bankruptcyBuffer,
      Rec.Market.eval_q.rewardAccrued,
      Rec.Market.q.rentTo]
    simp only [and_assoc]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, _, read, done⟩
    exact ⟨count, distinct, specs.mp sat, reads.mp read⟩
  · rintro ⟨count, distinct, sat, rest⟩
    exact ⟨count, distinct, specs.mpr sat, (), (), reads.mpr rest, rfl⟩

theorem market_met (d : CloseMkt) (ok : d.ok) : d.Meets (closeMarketBase d.c.slot) ∧
    (d.c.acctOrEmpty (d.key CloseMarket.dest)).lamports.toNat +
      (d.c.acctOrEmpty (d.key CloseMarket.mkt)).lamports.toNat < 2 ^ 64 :=
  d.met_closes_routed closeMarketBase 0 CloseMarket.dest routes_market (market_safe _)
    (market_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩) ok

theorem market_onlyIf : CloseMkt.OnlyIf := by
  intro d ok
  obtain ⟨meets, room⟩ := market_met d ok
  obtain ⟨count, distinct, ⟨wm, record, wd⟩, len, status, rent, legs, gains, pool, ins, bankruptcyBuffer, rewards⟩ :=
    (market_meets_iff d).mp meets
  exact ⟨count, distinct, (d.ix_size_iff 1 (by decide)).mp len, wm, wd, record, status, rent, legs, gains, pool, ins,
    bankruptcyBuffer, rewards, room⟩

theorem market_works : CloseMkt.Works := by
  intro d ⟨count, distinct, one, wm, wd, record, status, rent, legs, gains, pool, ins, bankruptcyBuffer, rewards, room⟩
  exact d.meets_closes_routed closeMarketBase 0 CloseMarket.dest routes_market (market_safe _)
    (market_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩)
    (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide)
    ((market_meets_iff d).mpr ⟨count, distinct, ⟨wm, record, wd⟩, (d.ix_size_iff 1 (by decide)).mpr one, status,
      rent, legs, gains, pool, ins, bankruptcyBuffer, rewards⟩) room

/-- What a successful close left. -/
theorem market_closed (d : CloseMkt) (ok : d.ok) :
    d.mkt.Closed ∧ d.after.acctOrEmpty d.dest.key =
      { d.c.acctOrEmpty d.dest.key with lamports := (d.after.acctOrEmpty d.dest.key).lamports } ∧
    (d.after.acctOrEmpty d.dest.key).lamports.toNat =
      (d.c.acctOrEmpty d.dest.key).lamports.toNat + (d.c.acctOrEmpty d.mkt.key).lamports.toNat ∧
    d.OnlyChanges [d.mkt.key, d.dest.key] := by
  obtain ⟨_, _, ⟨_, record, _⟩, _⟩ := (market_meets_iff d).mp (market_met d ok).1
  have ran := d.ran_routed routes_market ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨closed, paid, sum, only, _⟩ := Handler.closes_effect closeMarketBase 0 CloseMarket.dest
    d (market_safe d.c.slot) (market_bounded d.c.slot) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by change (0 : Fin 2) ≠ 1; decide)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => record.1) ok ran (show 2 < 2 ^ 64 by decide)
  exact ⟨closed _, paid, sum, only⟩

theorem market_effect : CloseMkt.Effect := by
  intro d ok
  obtain ⟨closed, paid, sum, only⟩ := market_closed d ok
  exact ⟨closed, sum, paid, only⟩

theorem market_money :
    ∀ d : CloseMkt, d.ok →
    ∀ dex vault, vault ≠ d.mkt.key → MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after := by
  intro d ok dex vault apart
  obtain ⟨closed, paid, _, only⟩ := market_closed d ok
  obtain ⟨_, _, ⟨_, record, _⟩, _, _, _, _, _, pool, ins, bankruptcyBuffer, rewards⟩ :=
    (market_meets_iff d).mp (market_met d ok).1
  obtain ⟨_, _, size, _⟩ := record
  have size' : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := size
  refine balanced_close d ok only paid closed.2.1 closed.2.2 (fun dex => ?_) dex vault apart
  have p : ¬ PortfolioOf d.c d.pid dex d.mkt.key := fun h => by
    have := h.2.1
    rw [size'] at this
    exact absurd this (by decide)
  have sum : d.mkt.before.realizedPool.toNat + d.mkt.before.crossMarginBuffer.toNat + d.mkt.before.rewardAccrued.toNat +
      d.mkt.before.bankruptcyBuffer.toNat = 0 := by
    rw [pool, ins, rewards, bankruptcyBuffer]
    rfl
  unfold owedBy
  dsimp only
  rw [ite_eq_right p]
  split
  · exact sum
  · rfl

end Percolator.Core.Audit.OwnerOps
