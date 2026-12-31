import Percolator.Core.Proofs.ApartStep
import Percolator.Core.Proofs.PaysRows
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TradeSentence11
import Percolator.Core.Proofs.TakeoverDone

/-!
# Never 3: only the owner takes money out, and names a matcher

What each operation owes to it (`OwnerOnlyOpStep`), the sentence from it, and the obligation for a trade and a
takeover. A step moves a portfolio's money to another record or moves tokens, never both: whoever records less after a
step without the owner's signature sees no token leave (`Mine.money`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.OwnerOnly

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never (removed)

/-- No account has fewer tokens. -/
def NoFall (c c' : Chain) : Prop := ∀ v, tokens c v ≤ tokens c' v

/-- `h'` is `h`, except for the sums and the mark of a bankruptcy. -/
def Sums (h h' : Rec.Portfolio) : Prop := OnlySums h { h' with bankrupt := h.bankrupt }

theorem Sums.of {h h' : Rec.Portfolio} (only : OnlySums h h') : Sums h h' := by
  unfold Sums OnlySums at *
  revert only
  cases h
  cases h'
  intro only
  simp_all

/-- A bankruptcy emptied the portfolio `p`, and the step closed it. -/
def Gone (c c' : Chain) (p : Pubkey) : Prop := Audit.Never.Emptied c p ∧ (c'.acctOrEmpty p).data.size = 0

/-- What a step leaves of the portfolio `p` when its owner did not sign. -/
structure Mine (pid dex p : Pubkey) (c c' : Chain) : Prop where
  still : PortfolioOf c' pid dex p
  only : Sums (portfolioAt c p) (portfolioAt c' p)
  money : NoFall c c' ∨ owedBy c pid dex p ≤ owedBy c' pid dex p

/-- One for each `IxOp`. -/
def OwnerOnlyOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → (portfolioAt c p).owner ∉ sg →
  Gone c c' p ∨ Mine dep.progId dex p c c'

theorem portfolio_same {pid dex p : Pubkey} {c c' : Chain} (is : PortfolioOf c pid dex p)
    (data : (c'.acctOrEmpty p).data = (c.acctOrEmpty p).data)
    (owner : (c'.acctOrEmpty p).owner = (c.acctOrEmpty p).owner) : PortfolioOf c' pid dex p := by
  unfold PortfolioOf portfolioAt at is ⊢
  rwa [data, owner]

/-- A portfolio that the step leaves alone. -/
theorem Mine.same {pid dex p : Pubkey} {c c' : Chain} (is : PortfolioOf c pid dex p)
    (data : (c'.acctOrEmpty p).data = (c.acctOrEmpty p).data)
    (owner : (c'.acctOrEmpty p).owner = (c.acctOrEmpty p).owner) : Mine pid dex p c c' where
  still := portfolio_same is data owner
  only := by
    unfold portfolioAt
    rw [data]
    rfl
  money := .inr (Nat.le_of_eq (Pays.owed_same data owner).symm)

theorem Mine.account {pid dex p : Pubkey} {c c' : Chain} (is : PortfolioOf c pid dex p)
    (same : c'.acctOrEmpty p = c.acctOrEmpty p) : Mine pid dex p c c' :=
  .same is (congrArg (·.data) same) (congrArg (·.owner) same)

/-- What a portfolio records. -/
theorem owed_portfolio {pid dex p : Pubkey} {c : Chain} (is : PortfolioOf c pid dex p) :
    owedBy c pid dex p = (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat := by
  have noMarket : ¬ MarketOf c pid dex p := fun m => absurd (is.2.1.symm.trans m.2.1) (by decide)
  exact (ite_eq_right noMarket).trans (ite_eq_left is)

/-! ### Tokens

Bytes 64 to 71, where a token account has its amount, are in a portfolio a part of its owner and in a market a part of
its price key. Neither ever changes. So no record has fewer tokens afterwards, whatever program this is. -/

theorem fall_none {c c' : Chain} {v : Pubkey} (owner : (c'.acctOrEmpty v).owner = (c.acctOrEmpty v).owner)
    (amount : (c'.acctOrEmpty v).splAmount = (c.acctOrEmpty v).splAmount) : tokens c v ≤ tokens c' v := by
  unfold tokens
  simp only [owner, amount]
  exact Nat.le_refl _

theorem fall_account {c c' : Chain} {v : Pubkey} (same : c'.acctOrEmpty v = c.acctOrEmpty v) :
    tokens c v ≤ tokens c' v := fall_none (congrArg (·.owner) same) (congrArg (·.splAmount) same)

theorem fall_portfolio {c c' : Chain} {pid x v : Pubkey} (was : PortfolioOf c pid x v) (is : PortfolioOf c' pid x v)
    (only : Sums (portfolioAt c v) (portfolioAt c' v)) : tokens c v ≤ tokens c' v := by
  refine fall_none (is.1.trans was.1.symm) ?_
  have owner : (portfolioAt c' v).owner = (portfolioAt c v).owner := by
    unfold Sums OnlySums at only
    exact (congrArg Rec.Portfolio.owner only :)
  exact congrArg Pubkey.w3 owner

theorem fall_market {c c' : Chain} {v : Pubkey}
    (owner : (c'.acctOrEmpty v).owner = (c.acctOrEmpty v).owner)
    (key : (marketAt c' v).oracleAuth = (marketAt c v).oracleAuth) : tokens c v ≤ tokens c' v :=
  fall_none owner (congrArg Pubkey.w2 key)

/-! ### From the instruction to the end of the transaction -/

theorem NoFall.committed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    (none_ : NoFall d.c d.after) : NoFall d.c d.committed := by
  intro v
  have either := removed d.c d.committed v
  rw [← d.after_eq ok] at either
  rcases either with same | ⟨-, empty, -⟩
  · exact Nat.le_trans (none_ v) (fall_account same.symm)
  · refine Nat.le_trans (none_ v) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _))
    unfold tokens ChainAcct.splAmount
    dsimp only
    rw [ByteArray.size_eq_zero_iff.mp empty]
    split
    · rfl
    · rfl

theorem Mine.committed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {dex p : Pubkey} (mine : Mine d.pid dex p d.c d.after) : Mine d.pid dex p d.c d.committed := by
  have long : (d.after.acctOrEmpty p).data.size ≠ 0 := by
    rw [mine.still.2.1]
    decide
  have eq := Pays.committed_after ok long
  refine ⟨portfolio_same mine.still (by rw [eq]) (by rw [eq]), ?_, mine.money.imp (·.committed ok) fun more => ?_⟩
  · have only := mine.only
    unfold portfolioAt at only ⊢
    rwa [eq]
  · exact Nat.le_trans more (Nat.le_of_eq (Pays.owed_same (by rw [eq]) (by rw [eq])))

/-- Only the accounts in `keys` change. -/
theorem Mine.of_keys {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {dex p : Pubkey}
    (is : PortfolioOf d.c d.pid dex p) (keys : List Pubkey) (rest : d.OnlyChanges keys)
    (each : p ∈ keys → Mine d.pid dex p d.c d.committed) : Mine d.pid dex p d.c d.committed := by
  by_cases mine : p ∈ keys
  · exact each mine
  · exact .account is (rest p mine)

theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      (portfolioAt d.c p).owner ∉ d.sg → Mine d.pid dex p d.c d.committed) :
    OwnerOnlyOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is unsigned
  refine .inr (Pays.of_call routed (Q := fun b => Mine dep.progId dex p c b) entry byte step
    (fun d ok pid same _ sgs => ?_))
  have := each d ok dex p (by rwa [pid, same]) (by rwa [pid, same]) (by rwa [same, sgs])
  rwa [pid, same] at this

/-- **3. Only I take my money out, and only I name who may trade for me**, from the list of operations. -/
theorem onlyMe (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, OwnerOnlyOpStep op) :
    OnlyMeTakesOutAndNamesAMatcher := by
  intro dep dex p c c' e ⟨reached, _, one⟩ is unsigned
  suffices out : Gone c c' p ∨ Mine dep.progId dex p c c' from
    out.imp id fun mine => ⟨mine.still, mine.only, fun falls => mine.money.resolve_left fun none_ =>
      absurd falls (Nat.not_lt.mpr (none_ _))⟩
  cases e with
  | ours metas sg data calls =>
    obtain ⟨bounds, ran⟩ := one.ran
    rw [show dep.entrypoint = Percolator.Core.program from reached.1] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    exact each _ listed dep dex p c c' metas sg data calls reached.1
      ((Never.reached_sane Never.opsStep reached).2 dex) rfl one is (unsigned metas sg data calls rfl)
  | other q =>
    obtain ⟨data, owner⟩ := Apart.other_still reached one dex p (.inl (.inr (.inr is)))
    exact .inr (.same is data owner)

/-! ### A trade and a takeover move no tokens -/

private theorem not_market {c : Chain} {pid x y p k : Pubkey} (is : PortfolioOf c pid x p) (m : MarketOf c pid y k) :
    p ≠ k := fun e => absurd (is.2.1.symm.trans (e ▸ m.2.1)) (by decide)

open Percolator.Core.Audit.TradeText Percolator.Core.Proofs.TradeDone in
theorem trade_noFall {d : Deal} {matcher : List Pubkey} (done : Done d matcher) : NoFall d.before d.after := by
  intro v
  by_cases one : v = d.a ∨ v = d.b
  · obtain ⟨was, is, -⟩ := trader done one
    exact fall_portfolio was is (.of (trader_of done one).2.1)
  by_cases traded : v ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    obtain ⟨account, m, now⟩ := market_after done mem
    exact fall_market account.1 ((congrArg Rec.Market.oracleAuth now).trans rfl)
  by_cases theirs : v ∈ matcher
  · refine Nat.le_trans (Nat.le_of_eq (ite_eq_right fun token => ?_)) (Nat.zero_le _)
    exact token.elim (done.plain v theirs).1 (done.plain v theirs).2
  · obtain ⟨_, _, _, _, _, -, -, -, written⟩ := done.calculation
    exact fall_account (written.only v (by simp_all))

open Percolator.Core.Audit.TradeText Percolator.Core.Proofs.TradeDone in
/-- **Ops 11 and 23**, whoever signs. -/
theorem trade {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {dex p : Pubkey}
    (is : PortfolioOf d.before d.pid dex p) : Mine d.pid dex p d.before d.after := by
  by_cases one : p = d.a ∨ p = d.b
  · obtain ⟨was, now, -⟩ := trader done one
    obtain rfl : d.dex = dex := was.2.2.2.symm.trans is.2.2.2
    exact ⟨now, .of (trader_of done one).2.1, .inl (trade_noFall done)⟩
  · refine .account is (kept done (.inl is.1) (fun e => one (.inl e)) (fun e => one (.inr e)) fun traded => ?_)
    obtain ⟨f, mem, same⟩ := List.mem_map.mp traded
    exact not_market is (done.markets f mem).1 same.symm

open Percolator.Core.Proofs.TakeoverDone in
/-- **Op 15**, whoever signs. -/
theorem takeover {h : TakeoverText.Hit} (done : Done h) {dex p : Pubkey} (is : PortfolioOf h.before h.pid dex p) :
    Mine h.pid dex p h.before h.after := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, account, market, loser, taker, rest⟩ := done.calculation
  have one : ∀ {q w y}, Side h q w y → PortfolioOf h.before h.pid h.dex q →
      PortfolioOf h.after h.pid h.dex q ∧ Sums (portfolioAt h.before q) (portfolioAt h.after q) := by
    intro q w y side was
    have only : OnlySums (portfolioAt h.before q) (portfolioAt h.after q) := by
      have header : portfolioAt h.after q = _ := side.header
      unfold OnlySums
      rw [header]
    refine ⟨⟨side.account.1.trans was.1, side.account.2.2.1.trans was.2.1, side.account.2.2.2.trans was.2.2.1, ?_⟩,
      .of only⟩
    rw [side.header]
    exact was.2.2.2
  have none_ : NoFall h.before h.after := by
    intro v
    by_cases m : v = h.market
    · subst m
      exact fall_market account.1 ((congrArg Rec.Market.oracleAuth market).trans rfl)
    by_cases l : v = h.loser
    · subst l
      obtain ⟨now, only⟩ := one loser done.records.1
      exact fall_portfolio done.records.1 now only
    by_cases t : v = h.taker
    · subst t
      obtain ⟨now, only⟩ := one taker done.records.2.1
      exact fall_portfolio done.records.2.1 now only
    exact fall_account (rest v (by simp [m, l, t]))
  by_cases l : p = h.loser
  · subst l
    obtain rfl : h.dex = dex := done.records.1.2.2.2.symm.trans is.2.2.2
    obtain ⟨now, only⟩ := one loser done.records.1
    exact ⟨now, only, .inl none_⟩
  by_cases t : p = h.taker
  · subst t
    obtain rfl : h.dex = dex := done.records.2.1.2.2.2.symm.trans is.2.2.2
    obtain ⟨now, only⟩ := one taker done.records.2.1
    exact ⟨now, only, .inl none_⟩
  have m := not_market is done.records.2.2
  exact .account is (rest p (by simp [m, l, t]))

end Percolator.Core.Proofs.OwnerOnly

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.OwnerOnly."
