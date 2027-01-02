import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.LentStep
import Percolator.Core.Proofs.ClearPositionSane

/-!
# The rows of the table that leave what is not booked

Each of them changes neither a price index of an active market, nor its pool, lent or owed money, nor a position that
has something unbooked.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exact Percolator.Core.Proofs.Never

/-- One account: what it has not booked in market `k` is the same before and after. -/
structure Same (c c' : Chain) (pid dex k a : Pubkey) : Prop where
  there : PortfolioOf c pid dex a → due c a k ≠ 0 → PortfolioOf c' pid dex a ∧ due c' a k = due c a k
  back : PortfolioOf c' pid dex a → due c' a k ≠ 0 → PortfolioOf c pid dex a ∧ due c' a k = due c a k

theorem due_of {c c' : Chain} {a k : Pubkey} (positions_ : positions c' a = positions c a)
    (index_ : ∀ s, index (marketAt c' k) s = index (marketAt c k) s) : due c' a k = due c a k := by
  unfold due held sided
  rw [positions_]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  unfold open_
  rw [index_]

/-- Market `k`: until it is resolved, its indices and at least its room stay. Resolved, `X` covers the cut. -/
def Market (X : Nat) (c c' : Chain) (pid dex k : Pubkey) : Prop := MarketOf c' pid dex k →
  ((marketAt c' k).status ≠ STATUS_RESOLVED →
    MarketOf c pid dex k ∧ (marketAt c k).status ≠ STATUS_RESOLVED ∧ room (marketAt c k) ≤ room (marketAt c' k) ∧
    ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
  ((marketAt c' k).status = STATUS_RESOLVED → Books X c pid dex k →
    (marketAt c' k).totalPosPnl.toNat ≤ (marketAt c' k).resolvedDen.toNat ∧
    (marketAt c' k).resolvedDen.toNat ≤ (marketAt c' k).resolvedNum.toNat + X)

theorem of_each {X : Nat} {c c' : Chain} {pid dex k : Pubkey} (owes : Books X c pid dex k)
    (market : Market X c c' pid dex k)
    (each : (∀ s, index (marketAt c' k) s = index (marketAt c k) s) →
      ∀ a, Same c c' pid dex k a ∨ c'.acctOrEmpty a = c.acctOrEmpty a) : Books X c' pid dex k := by
  intro is
  refine ⟨fun active => ?_, fun ended => (market is).2 ended owes⟩
  obtain ⟨was, live, money, index_⟩ := (market is).1 active
  have all : ∀ a, Same c c' pid dex k a := by
    intro a
    rcases each index_ a with same | eq
    · exact same
    have pfl : PortfolioOf c' pid dex a ↔ PortfolioOf c pid dex a := by
      unfold PortfolioOf portfolioAt
      rw [eq]
    have pos : positions c' a = positions c a := by
      unfold positions
      rw [eq]
    exact ⟨fun is _ => ⟨pfl.mpr is, due_of pos index_⟩, fun is _ => ⟨pfl.mp is, due_of pos index_⟩⟩
  exact (owes.live was live).frame money (fun a => (all a).there) (fun a => (all a).back)

theorem of_accounts {X : Nat} {c c' : Chain} {pid dex k : Pubkey} (owes : Books X c pid dex k) (keys : List Pubkey)
    (rest : ∀ a ∉ keys, c'.acctOrEmpty a = c.acctOrEmpty a) (market : Market X c c' pid dex k)
    (each : (∀ s, index (marketAt c' k) s = index (marketAt c k) s) → ∀ a ∈ keys, Same c c' pid dex k a) :
    Books X c' pid dex k :=
  of_each owes market fun index_ a => by
    by_cases mine : a ∈ keys
    · exact .inl (each index_ a mine)
    exact .inr (rest a mine)

/-- The same record. -/
theorem Market.record {X : Nat} {c c' : Chain} {pid dex k : Pubkey} (was : MarketOf c' pid dex k → MarketOf c pid dex k)
    (market : marketAt c' k = marketAt c k) : Market X c c' pid dex k := fun is =>
  ⟨fun live => ⟨was is, market ▸ live, Int.le_of_eq (by rw [market]), fun s => by rw [market]⟩,
    fun ended books => by
      rw [market] at ended ⊢
      exact (books (was is)).2 ended⟩

theorem Market.out {X : Nat} {c c' : Chain} {pid dex k : Pubkey} (eq : c'.acctOrEmpty k = c.acctOrEmpty k) :
    Market X c c' pid dex k := by
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [eq]
  refine .record (fun is => ?_) market
  unfold MarketOf at is ⊢
  rwa [eq, market] at is

theorem Market.gone {X : Nat} {c c' : Chain} {pid dex k : Pubkey}
    (size : (c'.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat) : Market X c c' pid dex k :=
  fun is => absurd is.2.1 size

theorem Market.lamports {X : Nat} {c c' : Chain} {pid dex k : Pubkey} {n : UInt64}
    (eq : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := n }) : Market X c c' pid dex k := by
  have data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by rw [eq]
  have owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by rw [eq]
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  refine .record (fun is => ?_) market
  unfold MarketOf at is ⊢
  rwa [data, owner, market] at is

/-- A market that is not resolved afterwards, with the same pool, loan, debts and indices. Its status may change. -/
theorem Market.alive {X : Nat} {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c.acctOrEmpty k).owner = pid) (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Market.marker)
    (dex' : (marketAt c' k).dex = (marketAt c k).dex)
    (before : (marketAt c k).status ≠ STATUS_RESOLVED) (after : (marketAt c' k).status ≠ STATUS_RESOLVED)
    (pool : (marketAt c' k).realizedPool = (marketAt c k).realizedPool)
    (lent : (marketAt c' k).crossMarginLent = (marketAt c k).crossMarginLent)
    (owed : (marketAt c' k).totalPosPnl = (marketAt c k).totalPosPnl)
    (long : (marketAt c' k).kLong = (marketAt c k).kLong)
    (short : (marketAt c' k).kShort = (marketAt c k).kShort)
    (leftLong : (marketAt c' k).remLong = (marketAt c k).remLong)
    (leftShort : (marketAt c' k).remShort = (marketAt c k).remShort) : Market X c c' pid dex k := fun is =>
  ⟨fun _ => ⟨⟨owner, size, marker, dex' ▸ is.2.2.2⟩, before, Int.le_of_eq (by
      unfold room
      rw [pool, lent, owed, leftLong, leftShort]), fun s => by
      unfold index
      rw [long, short]⟩, fun ended => absurd ended after⟩

/-- A resolved market keeps its ratio. -/
theorem Market.resolved {X : Nat} {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c.acctOrEmpty k).owner = pid) (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Market.marker)
    (dex' : (marketAt c' k).dex = (marketAt c k).dex)
    (before : (marketAt c k).status = STATUS_RESOLVED) (after : (marketAt c' k).status = STATUS_RESOLVED)
    (num : (marketAt c' k).resolvedNum = (marketAt c k).resolvedNum)
    (den : (marketAt c' k).resolvedDen = (marketAt c k).resolvedDen)
    (owed : (marketAt c' k).totalPosPnl.toNat ≤ (marketAt c k).totalPosPnl.toNat) : Market X c c' pid dex k := fun is =>
  ⟨fun live => absurd after live, fun _ books => by
    rw [num, den]
    have := (books ⟨owner, size, marker, dex' ▸ is.2.2.2⟩).2 before
    omega⟩

theorem Market.kept {X : Nat} {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c.acctOrEmpty k).owner = pid) (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Market.marker)
    (dex' : (marketAt c' k).dex = (marketAt c k).dex)
    (status : (marketAt c' k).status = (marketAt c k).status)
    (pool : (marketAt c' k).realizedPool = (marketAt c k).realizedPool)
    (lent : (marketAt c' k).crossMarginLent = (marketAt c k).crossMarginLent)
    (owed : (marketAt c' k).totalPosPnl = (marketAt c k).totalPosPnl)
    (long : (marketAt c' k).kLong = (marketAt c k).kLong)
    (short : (marketAt c' k).kShort = (marketAt c k).kShort)
    (leftLong : (marketAt c' k).remLong = (marketAt c k).remLong)
    (leftShort : (marketAt c' k).remShort = (marketAt c k).remShort)
    (num : (marketAt c' k).resolvedNum = (marketAt c k).resolvedNum)
    (den : (marketAt c' k).resolvedDen = (marketAt c k).resolvedDen) : Market X c c' pid dex k := by
  by_cases ended : (marketAt c k).status = STATUS_RESOLVED
  · exact .resolved owner size marker dex' ended (status.trans ended) num den (Nat.le_of_eq (by rw [owed]))
  · exact .alive owner size marker dex' ended (status ▸ ended) pool lent owed long short leftLong leftShort


/-- What one place adds to `due`. -/
def worth (m : Rec.Market) (k : Pubkey) (l : Rec.Leg) : Int :=
  if l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = k then open_ m l else 0

private theorem sum_filter {α : Type} (p : α → Bool) (g : α → Int) :
    ∀ l : List α, ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.sum_cons, ← sum_filter p g l]
    by_cases yes : p x
    · rw [List.filter_cons_of_pos yes, List.map_cons, List.sum_cons, ite_eq_left yes]
    · rw [List.filter_cons_of_neg yes, ite_eq_right yes, Int.zero_add]

/-- `due`, place by place. -/
theorem due_places (c : Chain) (a k : Pubkey) : due c a k =
    ((List.range 8).map fun j => worth (marketAt c k) k (positionIn (c.acctOrEmpty a).data j)).sum := by
  unfold due held sided positions
  rw [List.filter_filter, List.filter_filter, sum_filter, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply, worth, Bool.and_eq_true, decide_eq_true_eq, and_comm, and_left_comm]

/-- Every place adds what it added. -/
theorem due_of_worth {c c' : Chain} {a k : Pubkey}
    (index_ : ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (same : ∀ j < 8, worth (marketAt c k) k (positionIn (c'.acctOrEmpty a).data j) =
      worth (marketAt c k) k (positionIn (c.acctOrEmpty a).data j)) : due c' a k = due c a k := by
  rw [due_places, due_places]
  refine congrArg List.sum (List.map_congr_left fun j within => ?_)
  rw [← same j (List.mem_range.mp within)]
  unfold worth open_
  rw [index_]

theorem worth_flat (m : Rec.Market) (k : Pubkey) {l : Rec.Leg} (flat : l.side = SIDE_FLAT) : worth m k l = 0 :=
  ite_eq_right fun h => h.2.1 flat

theorem worth_free (m : Rec.Market) (k : Pubkey) {l : Rec.Leg} (free : l.active = 0) : worth m k l = 0 :=
  ite_eq_right fun h => h.1 free

/-! ## Accounts that have nothing to change -/

theorem Same.notPortfolio {c c' : Chain} {pid dex k a : Pubkey}
    (before : (c.acctOrEmpty a).data.size ≠ Rec.Portfolio.accountSize.toNat)
    (after : (c'.acctOrEmpty a).data.size ≠ Rec.Portfolio.accountSize.toNat) : Same c c' pid dex k a :=
  ⟨fun is => absurd is.2.1 before, fun is => absurd is.2.1 after⟩

/-- A token account of a payment: after the transaction it is one still, or it is removed. -/
theorem Same.token {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid dex k a : Pubkey} (before : (d.c.acctOrEmpty a).data.size = 165)
    (now : (d.committed.acctOrEmpty a).data.size = 165) : Same d.c d.after pid dex k a := by
  have size : (d.after.acctOrEmpty a).data.size = 165 ∨ (d.after.acctOrEmpty a).data.size = 0 := by
    rw [d.after_eq ok]
    exact (InitDex.emptied d.c d.committed a).imp_left fun eq => by rw [eq]; exact now
  refine .notPortfolio (by rw [before]; decide) ?_
  rcases size with h | h <;> rw [h] <;> decide

/-- Only lamports moved. -/
theorem Same.lamports {c c' : Chain} {pid dex k a : Pubkey} {n : UInt64}
    (eq : c'.acctOrEmpty a = { c.acctOrEmpty a with lamports := n })
    (index_ : ∀ s, index (marketAt c' k) s = index (marketAt c k) s) : Same c c' pid dex k a := by
  have data : (c'.acctOrEmpty a).data = (c.acctOrEmpty a).data := by rw [eq]
  have owner : (c'.acctOrEmpty a).owner = (c.acctOrEmpty a).owner := by rw [eq]
  have pfl : PortfolioOf c' pid dex a ↔ PortfolioOf c pid dex a := by
    unfold PortfolioOf portfolioAt
    rw [data, owner]
  have pos : positions c' a = positions c a := by
    unfold positions
    rw [data]
  exact ⟨fun is _ => ⟨pfl.mpr is, due_of pos index_⟩, fun is _ => ⟨pfl.mp is, due_of pos index_⟩⟩

/-- A market before and after. -/
theorem Same.market {c c' : Chain} {pid dex k a : Pubkey}
    (before : (c.acctOrEmpty a).data.size = Rec.Market.size.toNat)
    (after : (c'.acctOrEmpty a).data.size = Rec.Market.size.toNat) : Same c c' pid dex k a :=
  .notPortfolio (by rw [before]; decide) (by rw [after]; decide)

/-- A portfolio of the DEX before and after, with the same positions. -/
theorem Same.positions_ {c c' : Chain} {pid dex k a : Pubkey}
    (owner : (c.acctOrEmpty a).owner = pid) (size : (c.acctOrEmpty a).data.size = Rec.Portfolio.accountSize.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty a).data 0 = Rec.Portfolio.marker)
    (owner' : (c'.acctOrEmpty a).owner = pid)
    (size' : (c'.acctOrEmpty a).data.size = Rec.Portfolio.accountSize.toNat)
    (marker' : byteArrayReadU32 (c'.acctOrEmpty a).data 0 = Rec.Portfolio.marker)
    (dex' : (portfolioAt c' a).dex = (portfolioAt c a).dex)
    (same : due c' a k = due c a k) : Same c c' pid dex k a :=
  ⟨fun is _ => ⟨⟨owner', size', marker', dex'.trans is.2.2.2⟩, same⟩,
    fun is _ => ⟨⟨owner, size, marker, dex' ▸ is.2.2.2⟩, same⟩⟩

/-- Places that are the same give the same positions. -/
theorem positions_of_places {c c' : Chain} {a : Pubkey}
    (places : ∀ j < 8, positionIn (c'.acctOrEmpty a).data j = positionIn (c.acctOrEmpty a).data j) :
    positions c' a = positions c a := by
  unfold positions
  exact congrArg _ (List.map_congr_left fun j within => places j (List.mem_range.mp within))

/-- No places in use, no positions. -/
theorem due_free {c : Chain} {a k : Pubkey} (free : ∀ j < 8, (positionIn (c.acctOrEmpty a).data j).active = 0) :
    due c a k = 0 := by
  have none : positions c a = [] := by
    unfold positions
    refine List.filter_eq_nil_iff.mpr fun l has => ?_
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    simpa using free j (List.mem_range.mp within)
  unfold due held sided
  rw [none]
  rfl

/-! ## The payments -/

/-- Cross-margin buffer, bankruptcy buffer and reward are none of the three amounts of the balance. -/
theorem Market.money {X : Nat} {c c' : Chain} {pid dex k : Pubkey} {size : UInt64}
    (old : IsRecord (c.acctOrEmpty k) pid size Rec.Market.marker) (is : size = Rec.Market.size)
    {crossMarginBuffer bankruptcyBuffer reward : UInt64}
    (now : marketAt c' k = { marketAt c k with crossMarginBuffer := crossMarginBuffer,
                                               bankruptcyBuffer := bankruptcyBuffer, rewardAccrued := reward }) :
    Market X c c' pid dex k := by
  subst is
  exact .kept old.2.1 old.2.2.1 old.2.2.2 (by rw [now]) (by rw [now]) (by rw [now]) (by rw [now]) (by rw [now])
    (by rw [now]) (by rw [now]) (by rw [now]) (by rw [now]) (by rw [now]) (by rw [now])

open Percolator.Core.Audit.PayIn in
theorem payIn_books {X : Nat} {kind : Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) (dex k : Pubkey)
    (owes : Books X d.c d.pid dex k) : Books X d.after d.pid dex k := by
  have allowed := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := allowed
  obtain ⟨got, data, after, legs⟩ := Audit.PayIn.goalGetsIt kind d ok
  obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind d ok
  have moves := Audit.PayIn.tokensArrive kind d ok
  have out : ∀ a ∉ [d.goal.key, d.source.key, d.vault.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a not => d.after_of_onlyChanges ok only not
  refine of_accounts owes [d.goal.key, d.source.key, d.vault.key] out ?_ fun index_ a m => ?_
  · by_cases mine : k ∈ [d.goal.key, d.source.key, d.vault.key]
    rotate_left
    · exact .out (out k mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · cases kind with
      | portfolio =>
        refine .gone ?_
        rw [show (d.after.acctOrEmpty d.goal.key).data.size = Rec.Portfolio.accountSize.toNat from after.1.2.2.1]
        decide
      | crossMarginBuffer =>
        have gained : marketAt d.after d.goal.key = { marketAt d.c d.goal.key with
            crossMarginBuffer := (marketAt d.c d.goal.key).crossMarginBuffer + d.amount } := got
        exact .money takes.1 rfl gained
      | bankruptcyBuffer =>
        have gained : marketAt d.after d.goal.key = { marketAt d.c d.goal.key with
            bankruptcyBuffer := (marketAt d.c d.goal.key).bankruptcyBuffer + d.amount } := got
        exact .money takes.1 rfl gained
    all_goals
      refine fun is => absurd is.2.1 ?_
    · rcases (InitDex.emptied d.c d.committed d.source.key) with eq | eq <;>
        rw [d.after_eq ok, eq]
      · rw [moves.sourceBytes.2.1.trans moves.source.2.1]
        decide
      · decide
    · rcases (InitDex.emptied d.c d.committed d.vault.key) with eq | eq <;>
        rw [d.after_eq ok, eq]
      · rw [moves.destinationBytes.2.1.trans moves.destination.2.1]
        decide
      · decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · cases kind with
    | portfolio =>
      have gained : Rec.Portfolio.readBytes d.goal.new.data = { Rec.Portfolio.readBytes d.goal.old.data with
          capital := (Rec.Portfolio.readBytes d.goal.old.data).capital + d.amount, bankrupt := 0 } := got
      have same : positions d.after d.goal.key = positions d.c d.goal.key :=
        positions_of_places fun j within => legs rfl j within
      have dex' : (portfolioAt d.after d.goal.key).dex = (portfolioAt d.c d.goal.key).dex := by
        change (Rec.Portfolio.readBytes d.goal.new.data).dex = (Rec.Portfolio.readBytes d.goal.old.data).dex
        rw [gained]
      have old := takes.1
      exact .positions_ old.2.1 old.2.2.1 old.2.2.2 after.1.2.1 after.1.2.2.1 after.1.2.2.2 dex' (due_of same index_)
    | crossMarginBuffer => exact .market takes.1.2.2.1 after.1.2.2.1
    | bankruptcyBuffer => exact .market takes.1.2.2.1 after.1.2.2.1
  · exact .token ok moves.source.2.1 (moves.sourceBytes.2.1.trans moves.source.2.1)
  · exact .token ok moves.destination.2.1 (moves.destinationBytes.2.1.trans moves.destination.2.1)

/-- A market whose money moves out, and two token accounts. -/
theorem payOut_books {X : Nat} {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {dex k : Pubkey} {mkt dest vault : Pubkey} (owes : Books X d.c d.pid dex k)
    (rest : ∀ a ∉ [mkt, dest, vault], d.after.acctOrEmpty a = d.c.acctOrEmpty a)
    (old : IsRecord (d.c.acctOrEmpty mkt) d.pid Rec.Market.size Rec.Market.marker)
    (new : (d.after.acctOrEmpty mkt).data.size =
        Rec.Market.size.toNat) {crossMarginBuffer bankruptcyBuffer reward : UInt64}
    (now : marketAt d.after mkt =
      { marketAt d.c mkt with crossMarginBuffer := crossMarginBuffer,
                              bankruptcyBuffer := bankruptcyBuffer, rewardAccrued := reward })
    (first : (d.c.acctOrEmpty dest).data.size = 165 ∧ (d.committed.acctOrEmpty dest).data.size = 165)
    (second : (d.c.acctOrEmpty vault).data.size = 165 ∧ (d.committed.acctOrEmpty vault).data.size = 165) :
    Books X d.after d.pid dex k := by
  have token : ∀ a, (d.c.acctOrEmpty a).data.size = 165 ∧ (d.committed.acctOrEmpty a).data.size = 165 →
      Market X d.c d.after d.pid dex a := fun a t is => by
    refine absurd is.2.1 ?_
    rcases (InitDex.emptied d.c d.committed a) with eq | eq <;> rw [d.after_eq ok, eq]
    · rw [t.2]
      decide
    · decide
  refine of_accounts owes [mkt, dest, vault] rest ?_ fun _ a m => ?_
  · by_cases mine : k ∈ [mkt, dest, vault]
    rotate_left
    · exact .out (rest k mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · exact .money old rfl now
    · exact token k first
    · exact token k second
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact .market old.2.2.1 new
  · exact .token ok first.1 first.2
  · exact .token ok second.1 second.2

open Percolator.Core.Audit.PotPayout in
theorem potPayout_books {X : Nat} {pot : Pot} (d : Audit.PotPayout.Call pot) (ok : d.ok) (dex k : Pubkey)
    (owes : Books X d.c d.pid dex k) : Books X d.after d.pid dex k := by
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := Audit.PotPayout.onlyIf.1 pot d ok
  obtain ⟨now, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot d ok
  obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot d ok
  have moves := Audit.PotPayout.tokensArrive pot d ok
  have moved : marketAt d.after d.mkt.key = pot.take (marketAt d.c d.mkt.key) d.amount := now
  have first : (d.c.acctOrEmpty d.dest.key).data.size = 165 ∧ (d.committed.acctOrEmpty d.dest.key).data.size = 165 :=
    ⟨moves.destination.2.1, moves.destinationBytes.2.1.trans moves.destination.2.1⟩
  have second : (d.c.acctOrEmpty d.vault.key).data.size = 165 ∧
      (d.committed.acctOrEmpty d.vault.key).data.size = 165 :=
    ⟨moves.source.2.1, moves.sourceBytes.2.1.trans moves.source.2.1⟩
  cases pot
  all_goals
    exact payOut_books ok owes (fun a not => d.after_of_onlyChanges ok only not) isMkt after.2.2.1 moved first second

open Percolator.Core.Audit.Withdraw in
theorem withdraw_books {X : Nat} (d : Audit.Withdraw.Call) (ok : d.ok) (dex k : Pubkey)
    (owes : Books X d.c d.pid dex k) : Books X d.after d.pid dex k := by
  have p := Withdraw.did ok
  have old := p.isPortfolio
  have new := p.pflAfter ok
  obtain ⟨now, -, legs, -⟩ := Withdraw.yourFreeMoneyPays d ok
  have rest : ∀ a ∉ [d.pfl.key, d.dest.key, d.vault.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a not => d.after_of_onlyChanges ok p.only not
  have owner : d.pfl.new.owner = d.pid := by
    rw [new]
    exact old.2.1
  have size : d.pfl.new.data.size = Rec.Portfolio.accountSize.toNat := by
    rw [new]
    exact (Words.put_size _ _).trans old.2.2.1
  refine of_accounts owes [d.pfl.key, d.dest.key, d.vault.key] rest ?_ fun index_ a m => ?_
  · by_cases mine : k ∈ [d.pfl.key, d.dest.key, d.vault.key]
    rotate_left
    · exact .out (rest k mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · refine .gone ?_
      rw [show (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat from size]
      decide
    · refine fun is => absurd is.2.1 ?_
      rcases (InitDex.emptied d.c d.committed d.dest.key) with eq | eq <;> rw [d.after_eq ok, eq]
      · rw [p.paid.destinationBytes.2.1.trans p.paid.destination.2.1]
        decide
      · decide
    · refine fun is => absurd is.2.1 ?_
      rcases (InitDex.emptied d.c d.committed d.vault.key) with eq | eq <;> rw [d.after_eq ok, eq]
      · rw [p.paid.sourceBytes.2.1.trans p.paid.source.2.1]
        decide
      · decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · have same : positions d.after d.pfl.key = positions d.c d.pfl.key :=
      positions_of_places fun j within => legs j within
    have dex' : (portfolioAt d.after d.pfl.key).dex = (portfolioAt d.c d.pfl.key).dex := by
      change d.pfl.after.dex = d.pfl.before.dex
      rw [now]
    exact .positions_ old.2.1 old.2.2.1 old.2.2.2 owner size (Withdraw.capital_marker new old.2.2.1) dex'
      (due_of same index_)
  · exact .token ok p.paid.destination.2.1 (p.paid.destinationBytes.2.1.trans p.paid.destination.2.1)
  · exact .token ok p.paid.source.2.1 (p.paid.sourceBytes.2.1.trans p.paid.source.2.1)

/-! ## New and closed records -/

open Percolator.Core.Audit.InitDex in
theorem initDex_books {X : Nat} (d : Audit.InitDex.Call) (ok : d.ok) (dex k : Pubkey) (owes : Books X d.c d.pid dex k) :
    Books X d.after d.pid dex k := by
  refine of_each owes ?_ fun _ a => ?_
  · rcases InitDex.untouched d ok k with same | ⟨-, now⟩
    · exact .out same
    · exact .gone now.not_record.1
  rcases InitDex.untouched d ok a with same | ⟨before, now⟩
  · exact .inr same
  · exact .inl (.notPortfolio before.not_record.2 now.not_record.2)

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_books {X : Nat} (d : Audit.CreateMarket.Call) (ok : d.ok) (dex k : Pubkey) (sane : Sane d.c d.pid dex)
    (owes : Books X d.c d.pid dex k) : Books X d.after d.pid dex k := by
  have allowed := (Proofs.CreateMarket.works d).mp ok
  obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := allowed
  obtain ⟨-, record, now⟩ := Proofs.CreateMarket.exactlyAsAsked d ok
  obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges d ok
  have rest : ∀ a ∉ [d.dex.key, d.market.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a not => d.after_of_onlyChanges ok only not
  have dexSize : (d.after.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := dexData.2.2.trans isDex.2.2.1
  have after : (d.after.acctOrEmpty d.market.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have same : ∀ a, Same d.c d.after d.pid dex k a ∨ d.after.acctOrEmpty a = d.c.acctOrEmpty a := by
    intro a
    by_cases mine : a ∈ [d.dex.key, d.market.key]
    rotate_left
    · exact .inr (rest a mine)
    refine .inl (.notPortfolio ?_ ?_) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mine <;> rcases mine with rfl | rfl
    · rw [show (d.c.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat from isDex.2.2.1]
      decide
    · rw [show (d.c.acctOrEmpty d.market.key).data.size = Rec.Market.size.toNat from unused.2.2.1]
      decide
    · rw [dexSize]
      decide
    · rw [after]
      decide
  by_cases new : k = d.market.key
  rotate_left
  · refine of_each owes ?_ fun _ => same
    by_cases mine : k = d.dex.key
    · subst mine
      exact .gone (by rw [dexSize]; decide)
    exact .out (rest k (by simp [mine, new]))
  subst new
  refine .new (fun a is => ?_) ?_ ?_
  · have old : PortfolioOf d.c d.pid dex a ∧ positions d.after a = positions d.c a := by
      rcases same a with kept | eq
      · by_cases mine : a ∈ [d.dex.key, d.market.key]
        · refine absurd is.2.1 ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
          rcases mine with rfl | rfl
          · rw [dexSize]
            decide
          · rw [after]
            decide
        have eq := rest a mine
        unfold PortfolioOf portfolioAt positions at *
        rw [eq] at is ⊢
        exact ⟨is, rfl⟩
      · unfold PortfolioOf portfolioAt positions at *
        rw [eq] at is ⊢
        exact ⟨is, rfl⟩
    have none : held d.after a d.market.key = [] := by
      unfold held sided
      rw [old.2]
      refine List.filter_eq_nil_iff.mpr fun l has => ?_
      have known := ((sane.2.1 a old.1).2.2.2 l (List.mem_filter.mp has).1).1
      intro eq
      rw [of_decide_eq_true eq] at known
      have zero : (0 : UInt32) = Rec.Market.marker := unused.2.2.2.symm.trans known.2.2.1
      exact absurd zero (by decide)
    unfold due
    rw [none]
    rfl
  · have market : marketAt d.after d.market.key = d.market.after := rfl
    have zero : (Rec.Market.readBytes ByteArray.empty).realizedPool = 0 ∧
        (Rec.Market.readBytes ByteArray.empty).crossMarginLent = 0 ∧
        (Rec.Market.readBytes ByteArray.empty).totalPosPnl = 0 ∧
        (Rec.Market.readBytes ByteArray.empty).remLong = 0 ∧
        (Rec.Market.readBytes ByteArray.empty).remShort = 0 := by decide
    have none : d.market.after.realizedPool = 0 ∧ d.market.after.crossMarginLent = 0 ∧ d.market.after.totalPosPnl = 0 ∧
        d.market.after.remLong = 0 ∧ d.market.after.remShort = 0 := by
      rw [now]
      exact zero
    unfold room
    rw [market, none.1, none.2.1, none.2.2.1, none.2.2.2.1, none.2.2.2.2]
    exact Int.le_of_eq (by decide)
  · change d.market.after.status ≠ STATUS_RESOLVED
    rw [now]
    change STATUS_ACTIVE ≠ STATUS_RESOLVED
    decide

open Percolator.Core.Audit.Cranks in
theorem newPfl_books {X : Nat} (d : NewPfl) (ok : d.ok) (dex k : Pubkey) (owes : Books X d.c d.pid dex k) :
    Books X d.after d.pid dex k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, unused⟩ := (init_works d).mp ok
  obtain ⟨-, empty, record, -, only⟩ := init_effect d ok
  have rest : ∀ a ∉ [d.pfl.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  refine of_accounts owes [d.pfl.key] rest ?_ fun _ a m => ?_
  · by_cases mine : k = d.pfl.key
    · subst mine
      refine .gone ?_
      rw [show (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat from record.2.2.1]
      decide
    exact .out (rest k (by simp [mine]))
  obtain rfl := List.mem_singleton.mp m
  refine ⟨fun is => absurd (is.2.2.1.symm.trans unused) (by decide), fun _ full => absurd (due_free fun j
    within => ?_) full⟩
  have zero : positionIn (d.after.acctOrEmpty d.pfl.key).data j = noPosition := empty j within
  rw [zero]
  decide

open Percolator.Core.Audit.Cranks in
theorem windDown_books {X : Nat} (d : WindDown) (ok : d.ok) (dex k : Pubkey) (owes : Books X d.c d.pid dex k) :
    Books X d.after d.pid dex k := by
  have old := ((windDown_works d).mp ok).2.2.2.1
  obtain ⟨now, -, is, only⟩ := windDown_effect d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  have rest : ∀ a ∉ [d.mkt.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  refine of_accounts owes [d.mkt.key] rest ?_ fun _ a m => ?_
  · by_cases mine : k = d.mkt.key
    · subst mine
      have live : (marketAt d.c d.mkt.key).status = STATUS_ACTIVE := ((windDown_works d).mp ok).2.2.2.2.1
      refine .alive old.2.1 old.2.2.1 old.2.2.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [eq, now]; rfl
      · rw [live]; decide
      · rw [eq, now]
        change STATUS_WINDDOWN ≠ STATUS_RESOLVED
        decide
      all_goals rw [eq, now]; rfl
    exact .out (rest k (by simp [mine]))
  obtain rfl := List.mem_singleton.mp m
  exact .market old.2.2.1 is.2.2.1

theorem le_sum : ∀ {L : List Nat} {x : Nat}, x ∈ L → x ≤ L.sum
  | [], _, inside => absurd inside List.not_mem_nil
  | a :: L, x, inside => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp inside with rfl | inside
    · omega
    · have := le_sum inside
      omega

theorem min_nat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [show min a b = if a ≤ b then a else b from rfl]
  split
  · next le => have := UInt64.le_iff_toNat_le.mp le; omega
  · next le => have : ¬ a.toNat ≤ b.toNat := fun h => le (UInt64.le_iff_toNat_le.mpr h); omega

/-- Nobody has a position with units in the market: nothing is left to book. -/
theorem nothing_open {X : Nat} {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (is : MarketOf c pid dex k)
    (none : (marketAt c k).activeLegs = 0) (bal : Balanced X c pid dex k) :
    (marketAt c k).crossMarginLent.toNat + (marketAt c k).totalPosPnl.toNat ≤ (marketAt c k).realizedPool.toNat + X :=
  bal.covers fun p isP => due_settled fun l inside here => by
    let one (l : Rec.Leg) : Nat := if l.side = SIDE_FLAT then 0 else 1
    have count : heldIn c [p] k one ≤ (marketAt c k).activeLegs.toNat :=
      (sane.1 [p] (by simp) (fun q m => List.mem_singleton.mp m ▸ isP) k is).2.2.2
    obtain ⟨there, units_⟩ := List.mem_filter.mp inside
    have mine : one l ≤ (((positions c p).filter (·.market = k)).map one).sum :=
      le_sum (List.mem_map_of_mem (List.mem_filter.mpr ⟨there, decide_eq_true here⟩))
    have same : heldIn c [p] k one = (((positions c p).filter (·.market = k)).map one).sum + 0 := rfl
    have some : one l = 1 := ite_eq_right (of_decide_eq_true units_)
    rw [same, none] at count
    have zero : (0 : UInt64).toNat = 0 := rfl
    omega

open Percolator.Core.Audit.Resolve in
theorem resolve_books {X : Nat} (d : ResolveCall) (ok : d.ok) (dex k : Pubkey) (sane : Sane d.c d.pid dex)
    (owes : Books X d.c d.pid dex k) : Books X d.after d.pid dex k := by
  have allowed := resolve_onlyIf d ok
  have old := allowed.2.2.2.1
  obtain ⟨now, -, is, only⟩ := resolve_effect d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  have rest : ∀ a ∉ [d.mkt.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  refine of_accounts owes [d.mkt.key] rest ?_ fun _ a m => ?_
  · by_cases mine : k = d.mkt.key
    · subst mine
      have all : d.mkt.after.status = STATUS_RESOLVED ∧ d.mkt.after.dex = d.mkt.before.dex ∧
          d.mkt.after.resolvedNum = min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ∧
          d.mkt.after.resolvedDen = d.mkt.before.totalPosPnl ∧
          d.mkt.after.totalPosPnl = d.mkt.before.totalPosPnl := by
        rw [now]
        unfold settled handOn ResolveCall.resolved
        split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      intro is'
      refine ⟨fun live => absurd all.1 live, fun _ books => ?_⟩
      have was : MarketOf d.c d.pid dex d.mkt.key := ⟨old.2.1, old.2.2.1, old.2.2.2, all.2.1.symm.trans is'.2.2.2⟩
      have live : (marketAt d.c d.mkt.key).status ≠ STATUS_RESOLVED := by
        rw [show (marketAt d.c d.mkt.key).status = STATUS_WINDDOWN from allowed.2.2.2.2.1]
        decide
      have lacks : d.mkt.before.crossMarginLent.toNat + d.mkt.before.totalPosPnl.toNat ≤
          d.mkt.before.realizedPool.toNat + X :=
        nothing_open sane was allowed.2.2.2.2.2.2.2.2.2.1 (books.live was live)
      rw [eq, all.2.2.1, all.2.2.2.1, all.2.2.2.2, min_nat]
      omega
    exact .out (rest k (by simp [mine]))
  obtain rfl := List.mem_singleton.mp m
  exact .market old.2.2.1 is.2.2.1

open Percolator.Core.Audit.Resolve in
theorem claim_books {X : Nat} (d : ClaimCall) (ok : d.ok) (dex k : Pubkey) (owes : Books X d.c d.pid dex k) :
    Books X d.after d.pid dex k := by
  have allowed := claim_onlyIf d ok
  obtain ⟨-, -, -, -, -, oldM, oldP, -, -, -, -, -, flat, -⟩ := allowed
  obtain ⟨pflNow, mktNow, taken, others, -, -, mktRec, pflRec, only⟩ := claim_effect d ok
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  have rest : ∀ a ∉ [d.mkt.key, d.pfl.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  refine of_accounts owes [d.mkt.key, d.pfl.key] rest ?_ fun index_ a m => ?_
  · by_cases here : k = d.mkt.key
    · subst here
      have was : d.mkt.before.status = STATUS_RESOLVED := (claim_onlyIf d ok).2.2.2.2.2.2.2.2.1
      have all : d.mkt.after.status = d.mkt.before.status ∧ d.mkt.after.dex = d.mkt.before.dex ∧
          d.mkt.after.resolvedNum = d.mkt.before.resolvedNum ∧
          d.mkt.after.resolvedDen = d.mkt.before.resolvedDen ∧
          d.mkt.after.totalPosPnl = d.mkt.before.totalPosPnl - d.leg.posPnl := by
        rw [mktNow]
        unfold settled handOn ClaimCall.paid
        split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have less : d.leg.posPnl ≤ d.mkt.before.totalPosPnl := (claim_onlyIf d ok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      refine .resolved oldM.2.1 oldM.2.2.1 oldM.2.2.2 all.2.1 was (all.1.trans was) all.2.2.1 all.2.2.2.1 ?_
      rw [eq, all.2.2.2.2, UInt64.toNat_sub_of_le _ _ less]
      exact Nat.sub_le _ _
    by_cases mine : k = d.pfl.key
    · subst mine
      refine .gone ?_
      rw [show (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat from pflRec.2.2.1]
      decide
    exact .out (rest k (by simp [mine, here]))
  rcases List.mem_cons.mp m with rfl | m
  · exact .market oldM.2.2.1 mktRec.2.2.1
  obtain rfl := List.mem_singleton.mp m
  have dex' : (portfolioAt d.after d.pfl.key).dex = (portfolioAt d.c d.pfl.key).dex := by
    change d.pfl.after.dex = d.pfl.before.dex
    rw [pflNow]
  refine .positions_ oldP.2.1 oldP.2.2.1 oldP.2.2.2 pflRec.2.1 pflRec.2.2.1 pflRec.2.2.2 dex' ?_
  refine due_of_worth index_ fun j within => ?_
  by_cases mine : j = d.index
  · subst mine
    have now : positionIn (d.after.acctOrEmpty d.pfl.key).data d.index = noPosition := taken
    have before : positionIn (d.c.acctOrEmpty d.pfl.key).data d.index = d.leg := rfl
    rw [now, before, worth_free _ _ (by decide : noPosition.active = 0), worth_flat _ _ flat]
  · have same : positionIn (d.after.acctOrEmpty d.pfl.key).data j =
        positionIn (d.c.acctOrEmpty d.pfl.key).data j := others j within mine
    rw [same]

open Percolator.Core.Audit.OwnerOps in
theorem matcher_books {X : Nat} (d : Matcher) (ok : d.ok) (dex k : Pubkey) (owes : Books X d.c d.pid dex k) :
    Books X d.after d.pid dex k := by
  have old := (matcher_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨now, places, -, is, only⟩ := matcher_effect d ok
  have rest : ∀ a ∉ [d.pfl.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  refine of_accounts owes [d.pfl.key] rest ?_ fun index_ a m => ?_
  · by_cases mine : k = d.pfl.key
    · subst mine
      refine .gone ?_
      rw [show (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat from is.2.2.1]
      decide
    exact .out (rest k (by simp [mine]))
  obtain rfl := List.mem_singleton.mp m
  have same : positions d.after d.pfl.key = positions d.c d.pfl.key :=
    positions_of_places fun j within => places j within
  have dex' : (portfolioAt d.after d.pfl.key).dex = (portfolioAt d.c d.pfl.key).dex := by
    change d.pfl.after.dex = d.pfl.before.dex
    rw [now]
  exact .positions_ old.2.1 old.2.2.1 old.2.2.2 is.2.1 is.2.2.1 is.2.2.2 dex' (due_of same index_)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_books {X : Nat} (d : ClosePfl) (ok : d.ok) (dex k : Pubkey) (owes : Books X d.c d.pid dex k) :
    Books X d.after d.pid dex k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, free, -⟩ := portfolio_onlyIf d ok
  obtain ⟨closed, paid, -, only⟩ := portfolio_closed d ok
  have size := (gone d ok _ closed.2.1 closed.2.2).1
  have rest : ∀ a ∉ [d.pfl.key, d.owner.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  refine of_accounts owes [d.pfl.key, d.owner.key] rest ?_ fun index_ a m => ?_
  · by_cases mine : k ∈ [d.pfl.key, d.owner.key]
    rotate_left
    · exact .out (rest k mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact .gone fun h => absurd (size.symm.trans h) (by decide)
    · exact .lamports paid
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨fun _ full => absurd (due_free free) full, fun is => absurd (size.symm.trans is.2.1) (by decide)⟩
  obtain rfl := List.mem_singleton.mp m
  exact .lamports paid index_

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_books {X : Nat} (d : CloseEmptiedText.Call) (ok : d.ok) (dex k : Pubkey) (owes : Books X d.c d.pid dex k) :
    Books X d.after d.pid dex k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, free, -⟩ := CloseEmptiedText.onlyIf d ok
  obtain ⟨closed, paid, -, only⟩ := CloseEmptiedText.closed d ok
  have size := (gone d ok _ closed.2.1 closed.2.2).1
  have rest : ∀ a ∉ [d.pfl.key, d.taker.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  refine of_accounts owes [d.pfl.key, d.taker.key] rest ?_ fun index_ a m => ?_
  · by_cases mine : k ∈ [d.pfl.key, d.taker.key]
    rotate_left
    · exact .out (rest k mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact .gone fun h => absurd (size.symm.trans h) (by decide)
    · exact .lamports paid
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨fun _ full => absurd (due_free free) full, fun is => absurd (size.symm.trans is.2.1) (by decide)⟩
  obtain rfl := List.mem_singleton.mp m
  exact .lamports paid index_

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_books {X : Nat} (d : CloseMkt) (ok : d.ok) (dex k : Pubkey) (owes : Books X d.c d.pid dex k) :
    Books X d.after d.pid dex k := by
  have old := (market_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨closed, paid, -, only⟩ := market_closed d ok
  have size := (gone d ok _ closed.2.1 closed.2.2).1
  have rest : ∀ a ∉ [d.mkt.key, d.dest.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  refine of_accounts owes [d.mkt.key, d.dest.key] rest ?_ fun index_ a m => ?_
  · by_cases mine : k = d.mkt.key
    · subst mine
      exact .gone fun h => absurd (size.symm.trans h) (by decide)
    by_cases dest : k = d.dest.key
    · subst dest
      exact .lamports paid
    exact .out (rest k (by simp [mine, dest]))
  rcases List.mem_cons.mp m with rfl | m
  · refine .notPortfolio ?_ fun h => absurd (size.symm.trans h) (by decide)
    rw [show (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat from old.2.2.1]
    decide
  obtain rfl := List.mem_singleton.mp m
  exact .lamports paid index_

open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.ClearPosition in
/-- The closed position was settled, so it had nothing unbooked. -/
theorem clear_books {X : Nat} (r : Call) (h : r.Happened) (dex k : Pubkey) (owes : Books X r.c r.pid dex k) :
    Books X r.after r.pid dex k := by
  obtain ⟨i, l, n', f⟩ := facts r h
  refine of_accounts owes [r.mkt.key, r.pfl.key] f.others ?_ fun index_ a m => ?_
  · by_cases mine : k ∈ [r.mkt.key, r.pfl.key]
    rotate_left
    · exact .out (f.others k mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · obtain ⟨data, size, marker, eq⟩ := f.marketData
      have all : r.m'.dex = r.m.dex ∧ r.m'.status = r.m.status ∧ r.m'.realizedPool = r.m.realizedPool ∧
          r.m'.crossMarginLent = r.m.crossMarginLent ∧ r.m'.totalPosPnl = r.m.totalPosPnl ∧ r.m'.kLong = r.m.kLong ∧
          r.m'.kShort = r.m.kShort ∧ r.m'.remLong = r.m.remLong ∧ r.m'.remShort = r.m.remShort ∧
          r.m'.resolvedNum = r.m.resolvedNum ∧ r.m'.resolvedDen = r.m.resolvedDen := by
        rw [f.newMarket]
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact .kept f.marketOwner (by rw [f.marketSize]) f.marketMarker all.1 all.2.1 all.2.2.1 all.2.2.2.1
        all.2.2.2.2.1 all.2.2.2.2.2.1 all.2.2.2.2.2.2.1 all.2.2.2.2.2.2.2.1
        all.2.2.2.2.2.2.2.2.1 all.2.2.2.2.2.2.2.2.2.1 all.2.2.2.2.2.2.2.2.2.2
    · obtain ⟨data, size, marker, eq⟩ := f.portfolioData
      refine .gone ?_
      rw [eq]
      change data.size ≠ _
      rw [size]
      decide
  rcases List.mem_cons.mp m with rfl | m
  · obtain ⟨data, size, -, eq⟩ := f.marketData
    refine .market (by rw [f.marketSize]) ?_
    rw [eq]
    change data.size = _
    rw [size]
  obtain rfl := List.mem_singleton.mp m
  have same : due r.after r.pfl.key k = due r.c r.pfl.key k := by
    refine due_of_worth index_ fun j within => ?_
    by_cases mine : j = i
    rotate_left
    · rw [f.places.1 j within mine]
    subst mine
    have before : worth (marketAt r.c k) k (positionIn (r.c.acctOrEmpty r.pfl.key).data j) = 0 := by
      rw [f.here]
      unfold worth
      split
      · rename_i counts
        have mkt : k = r.mkt.key := by rw [← counts.2.2, f.market]
        unfold open_
        rw [mkt, show (index (marketAt r.c r.mkt.key) l.side) = l.entryK from f.settled.symm, Int.sub_self,
          Int.mul_zero]
      · rfl
    have after : worth (marketAt r.c k) k (positionIn (r.after.acctOrEmpty r.pfl.key).data j) = 0 := by
      by_cases gain : l.posPnl = 0
      · rw [f.places.2.2 gain]
        exact worth_free _ _ (by decide)
      · rw [f.places.2.1 gain]
        exact worth_flat _ _ rfl
    rw [before, after]
  have iff := portfolio_same f dex r.pfl.key
  exact ⟨fun is _ => ⟨iff.mpr is, same⟩, fun is _ => ⟨iff.mp is, same⟩⟩

end Percolator.Core.Proofs.Lent
