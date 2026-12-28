import Percolator.Core.Proofs.ExactHistory
import Percolator.Core.Proofs.HistoryMoney
import Percolator.Core.Proofs.OtherDexes
import Percolator.Core.Proofs.SaneAfter
import Percolator.Core.Proofs.TakeoverBooked
import Percolator.Core.Proofs.TakeoverSigned
import Percolator.Core.Proofs.TradeBooked
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TradeKeeps

/-!
# What the handlers of Op 11, 23 and 15 show the table, and the rows that every other row needs

`Trades` and `Takes` say of an accepted attempt what the rows need: it is a `Done`, the right ones signed, and it
changes no record of another DEX. `Done` needs a sane DEX, and some rows know that only of the DEX they speak of. That
is why the part about other DEXes stands alone: it has to come from the checks of the program.

Here are the rows that come before the three first tables (`saneOpStep_all`, `reached_exact_of`, `opMoney_all`). So this
file imports none of them. The other rows are in `TradeAttempts.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeAttempts

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Never (OnlyMarketCounters)
open Percolator.Core.Proofs.Never (LiveDex SaneOpStep Step)
open Percolator.Core.Proofs.OtherDexes (OthersStay)

variable {run : Ptr → SolanaM Unit} {op : UInt8}

/-- The entry of the history that `d` makes. -/
def entryOf (d : Attempt run op 0) : TxEntry := .ours d.metas d.sg d.ix d.calls

/-- `d` is the trade `t`, and `matcher` is the matcher's account in Op 23. -/
structure IsTrade (d : Attempt run op 0) (t : TradeText.Deal) (matcher : List Pubkey) : Prop where
  before : t.before = d.c
  after : t.after = d.after
  pid : t.pid = d.pid
  done : TradeDone.Done t matcher
  signed : TradeDone.Signed t (entryOf d)
  only : d.OnlyChanges (t.a :: t.b :: matcher ++ t.fills.map (·.market))
  /-- The matcher left its answer in its account, so the account is not removed. -/
  answered : ∀ k ∈ matcher, (d.after.acctOrEmpty k).data.size ≠ 0

/-- `d` is the takeover `h`. -/
structure IsTakeover (d : Attempt run op 0) (h : TakeoverText.Hit) : Prop where
  before : h.before = d.c
  after : h.after = d.after
  pid : h.pid = d.pid
  done : TakeoverDone.Done h
  signed : TakeoverDone.Signed h (entryOf d)
  only : d.OnlyChanges [h.market, h.loser, h.taker]

/-- **What the handlers of Op 11 and Op 23 show.** -/
def Trades (d : Attempt run op 0) : Prop := ∃ dex, OthersStay d.c d.after d.pid dex ∧
  (Sane d.c d.pid dex → ∃ t matcher, t.dex = dex ∧ IsTrade d t matcher)

/-- **What the handler of Op 15 shows.** -/
def Takes (d : Attempt run op 0) : Prop := ∃ dex, OthersStay d.c d.after d.pid dex ∧
  (Sane d.c d.pid dex → ∃ h : TakeoverText.Hit, h.dex = dex ∧ IsTakeover d h)

/-! ### No account is removed at the end of the transaction -/

/-- What has no SOL after the call is as it was before. -/
def Clean (d : Attempt run op 0) : Prop := ∀ k, (d.committed.acctOrEmpty k).lamports = 0 →
  SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)

/-- If every account that the call changes still has data, the end of the transaction removes nothing. -/
theorem after_committed {d : Attempt run op 0} (ok : d.ok) {keys : List Pubkey} (only : d.OnlyChanges keys)
    (full : ∀ k ∈ keys, (d.after.acctOrEmpty k).data.size ≠ 0) : d.after = d.committed ∧ Clean d := by
  have none_ : ∀ k a, d.committed.accts k = some a →
      ¬ (a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)) := by
    intro k a get gone
    by_cases member : k ∈ keys
    · refine full k member ?_
      rw [d.after_eq ok]
      have empty : (removeEmptied d.c d.committed).accts k = none := by
        simp only [removeEmptied, get, ite_eq_left gone]
      unfold Chain.acctOrEmpty
      rw [empty]
      rfl
    · refine gone.2 ?_
      rw [only k member]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, fun k empty => ?_⟩
  rotate_left
  · cases get : d.committed.accts k with
    | none =>
      by_cases member : k ∈ keys
      · refine absurd ?_ (full k member)
        rw [d.after_eq ok]
        simp only [Chain.acctOrEmpty, removeEmptied, get]
        rfl
      · rw [only k member]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some a =>
      have here : d.committed.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
      exact Classical.byContradiction fun no => none_ k a get ⟨here ▸ empty, no⟩
  rw [d.after_eq ok]
  have accts : (removeEmptied d.c d.committed).accts = d.committed.accts := by
    funext k
    cases get : d.committed.accts k with
    | none => simp only [removeEmptied, get]
    | some a => simp only [removeEmptied, get, ite_eq_right (none_ k a get)]
  have eq : ∀ b : Chain, (removeEmptied d.c b).accts = b.accts → removeEmptied d.c b = b := by
    intro b same
    unfold removeEmptied at same ⊢
    cases b
    simp only at same
    simp only [same]
  exact eq _ accts

private theorem sizes : Rec.Market.size.toNat ≠ 0 ∧ Rec.Portfolio.accountSize.toNat ≠ 0 ∧
    Rec.Dex.size.toNat ≠ Rec.Market.size.toNat ∧ Rec.Dex.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide

/-! ### The same trade, written over the history's chains -/

/-- The trade of `d` in `dex`, from the chain before to the chain that the history goes on from. -/
def dealOf (d : Attempt run op 0) (dex a b : Pubkey) (fills : List TradeText.Fill) : TradeText.Deal :=
  ⟨d.c, d.committed, d.pid, dex, a, b, fills⟩

/-- The takeover of `d` in `dex`, over the same chains. -/
def hitOf (d : Attempt run op 0) (h : TakeoverText.Hit) : TakeoverText.Hit :=
  { h with before := d.c, after := d.committed, pid := d.pid }

theorem IsTrade.over {d : Attempt run op 0} (ok : d.ok) {t : TradeText.Deal} {matcher : List Pubkey}
    (is : IsTrade d t matcher) : (d.after = d.committed ∧ Clean d) ∧
    TradeDone.Done (dealOf d t.dex t.a t.b t.fills) matcher ∧
    TradeDone.Signed (dealOf d t.dex t.a t.b t.fills) (entryOf d) := by
  have still := after_committed ok is.only fun k mem => by
    rw [← is.after]
    simp only [List.cons_append, List.mem_cons, List.mem_append] at mem
    rcases mem with one | one | one | one
    · rw [(TradeDone.trader is.done (.inl one)).2.1.2.1]
      exact sizes.2.1
    · rw [(TradeDone.trader is.done (.inr one)).2.1.2.1]
      exact sizes.2.1
    · rw [is.after]
      exact is.answered k one
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp one
      rw [(TradeDone.market_after is.done mem).1.2.2.1, (is.done.markets f mem).1.2.1]
      exact sizes.1
  have same : dealOf d t.dex t.a t.b t.fills = t := by
    unfold dealOf
    rw [← still.1, ← is.after, ← is.before, ← is.pid]
  exact ⟨still, same.symm ▸ is.done, same.symm ▸ is.signed⟩

theorem IsTakeover.over {d : Attempt run op 0} (ok : d.ok) {h : TakeoverText.Hit} (is : IsTakeover d h) :
    (d.after = d.committed ∧ Clean d) ∧ TakeoverDone.Done (hitOf d h) ∧
    TakeoverDone.Signed (hitOf d h) (entryOf d) := by
  have still := after_committed ok is.only fun k mem => by
    rw [← is.after]
    obtain ⟨_, _, _, _, _, _, -, -, account, -, loser, taker, -⟩ := is.done.calculation
    obtain ⟨isLoser, isTaker, isMarket⟩ := is.done.records
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · rw [account.2.2.1, isMarket.2.1]
      exact sizes.1
    · rw [loser.account.2.2.1, isLoser.2.1]
      exact sizes.2.1
    · rw [taker.account.2.2.1, isTaker.2.1]
      exact sizes.2.1
  have same : hitOf d h = h := by
    unfold hitOf
    rw [← still.1, ← is.after, ← is.before, ← is.pid]
  exact ⟨still, same.symm ▸ is.done, same.symm ▸ is.signed⟩

/-! ### What the first three tables need -/

/-- What a call does that moves money only between the records of one DEX. -/
structure Quiet (d : Attempt run op 0) : Prop where
  still : d.after = d.committed
  clean : Clean d
  dexes : ∀ k, DexOf d.c d.pid k ∨ DexOf d.committed d.pid k → d.committed.acctOrEmpty k = d.c.acctOrEmpty k
  markets : ∀ x k, MarketOf d.committed d.pid x k → MarketOf d.c d.pid x k ∧
    OnlyMarketCounters (marketAt d.c k) (marketAt d.committed k)
  portfolios : ∀ x k, PortfolioOf d.committed d.pid x k → PortfolioOf d.c d.pid x k
  sane : ∀ x, Sane d.c d.pid x → Sane d.committed d.pid x
  exact_ : ∀ x, ExactCounts d.c d.pid x → ExactCounts d.committed d.pid x
  books : ∀ x v, (d.c.acctOrEmpty v).owner = splTokenProgId → (d.c.acctOrEmpty v).data.size = 165 →
    ∃ mine : List Pubkey, mine.Nodup ∧ MoneyBooked d.pid x v mine d.c d.committed ∧
      d.committed.acctOrEmpty v = d.c.acctOrEmpty v

theorem Quiet.step {d : Attempt run op 0} (quiet : Quiet d) : Step d.pid d.c d.committed := by
  have same : ∀ k, DexOf d.c d.pid k → dexAt d.committed k = dexAt d.c k := fun k is => by
    unfold dexAt
    rw [quiet.dexes k (.inl is)]
  refine ⟨fun k live => ⟨⟨?_, ?_⟩, ?_⟩, fun x k is => .inl (quiet.markets x k is),
    fun x k is => .inl (quiet.portfolios x k is), fun k is => .inl ?_, fun k live => ?_⟩
  · have is := live.1
    unfold DexOf at is ⊢
    rwa [quiet.dexes k (.inl live.1)]
  · rw [quiet.dexes k (.inl live.1)]
    exact live.2
  · rw [same k live.1]
    exact UInt64.le_refl _
  · have eq := quiet.dexes k (.inr is)
    unfold DexOf at is ⊢
    rwa [eq] at is
  · rw [same k live.1]

/-! ### Both kinds of call are such calls -/

/-- What bears the marker of a record is no matcher's answer. -/
private theorem no_answer {v : UInt32} (is : v = Rec.Dex.marker ∨ v = Rec.Market.marker ∨ v = Rec.Portfolio.marker) :
    v ≠ MAGIC_MRET := by
  rcases is with rfl | rfl | rfl
  · decide
  · decide
  · decide

/-- The counts of another DEX, whose records all stay. -/
private theorem exact_other {pid dex : Pubkey} {c c' : Chain}
    (keep : ∀ k, MarketOf c' pid dex k ∨ MarketOf c pid dex k ∨ PortfolioOf c' pid dex k ∨ PortfolioOf c pid dex k →
      c'.acctOrEmpty k = c.acctOrEmpty k)
    (was : ExactCounts c pid dex) : ExactCounts c' pid dex := by
  refine Exact.of_records was (fun k => ⟨fun h => ?_, fun h => ?_⟩) (fun k => ⟨fun h => ?_, fun h => ?_⟩)
    fun k is => congrArg (·.data) (keep k (is.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))))
  · have eq := keep k (.inl h)
    unfold MarketOf marketAt at h ⊢
    rwa [eq] at h
  · have eq := keep k (.inr (.inl h))
    unfold MarketOf marketAt at h ⊢
    rwa [eq]
  · have eq := keep k (.inr (.inr (.inl h)))
    unfold PortfolioOf portfolioAt at h ⊢
    rwa [eq] at h
  · have eq := keep k (.inr (.inr (.inr h)))
    unfold PortfolioOf portfolioAt at h ⊢
    rwa [eq]

theorem Trades.quiet {d : Attempt run op 0} (shows : Trades d) (ok : d.ok) (sane : ∀ x, Sane d.c d.pid x) :
    Quiet d := by
  obtain ⟨dex, -, there⟩ := shows
  obtain ⟨t, matcher, -, is⟩ := there (sane dex)
  obtain ⟨still, done, -⟩ := is.over ok
  refine ⟨still.1, still.2, fun k is => ?_, fun x k is => ⟨TradeDone.was_market done is, ?_⟩, fun x k is => ?_,
    fun x s => ?_, fun x was => ?_, fun x v owner size => ?_⟩
  · have long : (d.c.acctOrEmpty k).data.size = Rec.Dex.size.toNat ∨
        (d.committed.acctOrEmpty k).data.size = Rec.Dex.size.toNat := is.imp (·.2.1) (·.2.1)
    have no : ∀ p, p = t.a ∨ p = t.b → k ≠ p := fun p one e => by
      obtain ⟨was, now, -⟩ := TradeDone.trader done one
      rcases long with h | h
      · exact sizes.2.2.2 (h.symm.trans (e ▸ was.2.1))
      · exact sizes.2.2.2 (h.symm.trans (e ▸ now.2.1))
    refine TradeDone.kept done (is.imp (·.1) fun h => ⟨h.1, no_answer (.inl h.2.2)⟩) (no _ (.inl rfl))
      (no _ (.inr rfl)) fun traded => ?_
    obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have was := (done.markets f mem).1.2.1
    rcases long with h | h
    · exact sizes.2.2.1 (h.symm.trans was)
    · exact sizes.2.2.1 (h.symm.trans ((TradeDone.market_after done mem).1.2.2.1.trans was))
  · rcases TradeDone.traded_or_kept done (.inr is.2.1)
        (.inr ⟨is.1, no_answer (.inr (.inl is.2.2.1))⟩) with traded | same
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      obtain ⟨-, m, now⟩ := TradeDone.market_after done mem
      have now : marketAt d.committed f.market = TradeDone.marketWith (marketAt d.c f.market) m := now
      rw [now]
      rfl
    · have same : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := same
      unfold marketAt
      rw [same]
      rfl
  · by_cases one : k = t.a ∨ k = t.b
    · obtain ⟨was, now, -⟩ := TradeDone.trader done one
      exact (now.2.2.2.symm.trans is.2.2.2 : t.dex = x) ▸ was
    · have same : d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
        TradeDone.kept done (.inr ⟨is.1, no_answer (.inr (.inr is.2.2.1))⟩) (fun e => one (.inl e))
            (fun e => one (.inr e)) fun traded => by
          obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
          have long := (TradeDone.market_after done mem).1.2.2.1.trans (done.markets f mem).1.2.1
          exact absurd (is.2.1.symm.trans long) (by decide)
      unfold PortfolioOf portfolioAt at is ⊢
      rwa [same] at is
  · exact (TradeDone.keepsSane done (sane t.dex)).1 x s
  · by_cases here : x = t.dex
    · subst here
      exact TradeDone.exactCounts done (sane _) was
    · exact exact_other (TradeDone.other_dex done here) was
  · have same : d.committed.acctOrEmpty v = d.c.acctOrEmpty v := is.only v fun mem => by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at mem
      rcases mem with rfl | rfl | one | one
      · exact absurd (size.symm.trans done.records.1.2.1) (by decide)
      · exact absurd (size.symm.trans done.records.2.2.1) (by decide)
      · exact (done.plain v one).1 owner
      · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp one
        exact absurd (size.symm.trans (done.markets f mem).1.2.1) (by decide)
    obtain ⟨sum, others⟩ := TradeDone.records_booked done (sane t.dex) x
    refine ⟨_, TradeDone.changed_nodup done, ⟨?_, others⟩, same⟩
    have held : tokens d.committed v = tokens d.c v := by
      unfold tokens
      rw [same]
    rw [held]
    exact congrArg (· + tokens d.c v) sum

theorem Takes.quiet {d : Attempt run op 0} (shows : Takes d) (ok : d.ok) (sane : ∀ x, Sane d.c d.pid x) :
    Quiet d := by
  obtain ⟨dex, -, there⟩ := shows
  obtain ⟨h, -, is⟩ := there (sane dex)
  obtain ⟨still, done, signed⟩ := is.over ok
  have here : Sane d.c d.pid h.dex := sane h.dex
  have kinds := TakeoverDone.kinds_after done here
  obtain ⟨account, long, short, legs, now⟩ := TakeoverDone.market_after done here
  have now : marketAt d.committed h.market =
      { marketAt d.c h.market with rawBasisLong := long, rawBasisShort := short, activeLegs := legs } := now
  refine ⟨still.1, still.2, fun k is => ?_, fun x k is => ⟨TakeoverDone.was_market done here is, ?_⟩, fun x k is => ?_,
    fun x s => ?_, fun x was => ?_, fun x v owner size => ?_⟩
  · have size : (d.c.acctOrEmpty k).data.size = Rec.Dex.size.toNat ∨
        (d.committed.acctOrEmpty k).data.size = Rec.Dex.size.toNat := is.imp (·.2.1) (·.2.1)
    have no : ∀ p, p = h.loser ∨ p = h.taker → k ≠ p := fun p one e => by
      obtain ⟨same, -, -, -, -, was⟩ := TakeoverDone.party done one
      rcases size with z | z
      · exact sizes.2.2.2 (z.symm.trans (e ▸ was.2.1))
      · exact sizes.2.2.2 (z.symm.trans (e ▸ same.2.2.1.trans was.2.1))
    refine TakeoverDone.stranger done (no _ (.inl rfl)) (no _ (.inr rfl)) fun e => ?_
    subst e
    have was := done.records.2.2.2.1
    rcases size with z | z
    · exact sizes.2.2.1 (z.symm.trans was)
    · exact sizes.2.2.1 (z.symm.trans (account.2.2.1.trans was))
  · rcases TakeoverDone.traded_or_kept done (.inr is.2.1) with rfl | same
    · change OnlyMarketCounters (marketAt d.c h.market) (marketAt d.committed h.market)
      rw [now]
      rfl
    · have same : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := same
      unfold marketAt
      rw [same]
      rfl
  · by_cases one : k = h.loser ∨ k = h.taker
    · obtain ⟨-, -, -, -, -, was⟩ := TakeoverDone.party done one
      have after := (kinds k).2.1.mpr was
      exact (after.2.2.2.symm.trans is.2.2.2 : h.dex = x) ▸ was
    · have same : d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
        TakeoverDone.stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) fun e => by
          subst e
          exact absurd (is.2.1.symm.trans (account.2.2.1.trans done.records.2.2.2.1)) (by decide)
      unfold PortfolioOf portfolioAt at is ⊢
      rwa [same] at is
  · exact (TakeoverDone.keepsSane done here (TakeoverDone.once_after done here signed)).1 x s
  · by_cases mine : x = h.dex
    · subst mine
      exact TakeoverDone.exactCounts done here was
    · exact exact_other (TakeoverDone.other_dex done here mine) was
  · have same : d.committed.acctOrEmpty v = d.c.acctOrEmpty v := is.only v fun mem => by
      obtain ⟨isLoser, isTaker, isMarket⟩ := done.records
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact absurd (size.symm.trans isMarket.2.1) (by decide)
      · exact absurd (size.symm.trans isLoser.2.1) (by decide)
      · exact absurd (size.symm.trans isTaker.2.1) (by decide)
    obtain ⟨sum, others⟩ := TakeoverDone.records_booked done here x
    refine ⟨_, TakeoverDone.records_once done, ⟨?_, others⟩, same⟩
    have held : tokens d.committed v = tokens d.c v := by
      unfold tokens
      rw [same]
    rw [held]
    exact congrArg (· + tokens d.c v) sum

/-! ### The rows -/

/-- **The row in `saneOpStep_all`.** -/
theorem sane_row (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → Quiet d) : SaneOpStep op :=
  Never.saneOpStep_of_handler routed fun _ d ok _ _ _ sane =>
    ⟨(each d ok sane).step, fun x => (each d ok sane).sane x (sane x)⟩

/-- **The row in `reached_exact_of`.** -/
theorem exact_row (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → Quiet d) : Exact.ExactStep op :=
  Exact.exactStep_of_handler routed fun d ok sane was x => by
    rw [(each d ok sane).still]
    exact (each d ok sane).exact_ x (was x)

/-- **The row in `opMoney_all`.** -/
theorem money_row (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → Quiet d) : Never.OpMoney op :=
  Never.opMoney_of_handler routed fun dep d ok pid _ numbered sane _ _ step => by
    have quiet := each d ok sane
    refine Never.moneyStep_booked d ok step numbered pid (fun k empty => ?_) (fun k is => ?_)
      fun x _ _ old => ?_
    · exact .inl (quiet.clean k empty)
    · have eq := quiet.dexes k (.inr is)
      unfold DexOf at is ⊢
      rwa [eq] at is
    · obtain ⟨mine, once, money, same⟩ := quiet.books x (vaultOf d.c x) old.1.1.1 old.1.1.2.1
      rw [quiet.still]
      exact Never.booked_of once money (Never.sameVault_refl same)

/-- The three rows that the others are built on. -/
structure FirstRows (op : UInt8) : Prop where
  sane : SaneOpStep op
  exact_ : Exact.ExactStep op
  money : Never.OpMoney op

/-- **Op 11 and 23.** -/
theorem FirstRows.trades (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → Trades d) : FirstRows op :=
  have each := fun d ok sane => (shows d ok).quiet ok sane
  ⟨sane_row routed each, exact_row routed each, money_row routed each⟩

/-- **Op 15.** -/
theorem FirstRows.takes (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → Takes d) : FirstRows op :=
  have each := fun d ok sane => (shows d ok).quiet ok sane
  ⟨sane_row routed each, exact_row routed each, money_row routed each⟩

end Percolator.Core.Proofs.TradeAttempts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeAttempts."
