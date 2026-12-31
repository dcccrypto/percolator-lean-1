import Percolator.Matchers.Proofs.CanTradeFrame
import Percolator.Matchers.Proofs.LimitBookTrade
import Percolator.Matchers.Proofs.LimitExample
import Percolator.Matchers.Proofs.PropAmmTradeExample

/-!
# A history that leaves a book for the trade of `MakerIsSafeExample`

`InitBook` and two `PlaceOrder` make the matcher's account of that example a limit book, with one sell order at 101 in
each of the two markets. The chain that they leave differs from the one of that example only in that account and in the
instructions account. `LimitBookTradeNV` makes the trade there.
-/
set_option autoImplicit false

namespace Percolator.LimitBook.Audit.Trade.Example
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.LimitBook
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Audit.TradeOp23.Example (accountsWith passed metas signers marketKeys)
open Percolator.Core.Proofs.TradeExamples (key)
open Percolator.Matchers.Audit.MatcherTrade
open Percolator.LimitBook.Proofs.Example (patch bounds_of stepped)
open Percolator.LimitBook.Proofs (effects works)
namespace MS
export Percolator.Core.Proofs.MakerIsSafe.Example (chain trade data orders orders_two orders_are request request_is
  sane covers setup happened canTrade offers fills fills_are
  limitsAllow sane_frame)
end MS

/-! ### The chain -/

/-- The instructions account while this `TradeWithMatcher` runs. -/
def sysvar : ChainAcct :=
  let b := patch (List.replicate 330 0) 0 [1, 0, 4, 0]
  let b := patch b 4 [8, 0]
  let b := patch b (4 + 3) (pubkeyToBytes (key 10))
  let b := patch b (4 + 102) (pubkeyToBytes (key 51))
  let b := patch b (4 + 168) (pubkeyToBytes (key 41))
  let b := patch b (4 + 2 + 8 * 33) (pubkeyToBytes (key 1))
  let b := patch b (4 + 34 + 8 * 33) [20, 0, IxOp.tradeWithMatcher]
  ⟨DslIxSysvar.sysvarInstructionsId, ⟨9, 0, 0, 0⟩, 1, ⟨⟨b⟩⟩, false⟩

/-- The matcher's account before it is a book: 896 zeros. -/
def blankBook (who : Pubkey) : ChainAcct := ⟨key 41, who, 1, ⟨⟨List.replicate 896 0⟩⟩, false⟩

/-- The accounts of the Core example, with the instructions account and the zeroed account in front. -/
def listed (who : Pubkey) : List ChainAcct := blankBook who :: sysvar :: accountsWith []

def start (who : Pubkey) : Chain := WitnessAuto.mkChain 1 (listed who)

/-- The Core example's chain with the instructions account. -/
def between : Chain := WitnessAuto.mkChain 1 (sysvar :: accountsWith Percolator.Core.Proofs.MakerIsSafe.Example.context)

def dep : Deployment := Deployment.anyone (key 40) LimitBook.entry (fun _ => False) (fun _ => False)

private theorem miss {a : ChainAcct} {k : Pubkey} (h : k ≠ a.key) : (a.key == k) = false :=
  beq_false_of_ne fun e => h e.symm

/-- Away from the two accounts, everything is as in the Core example. -/
theorem between_same (k : Pubkey) (other : k ≠ sysvar.key) :
    between.acctOrEmpty k = MS.chain.acctOrEmpty k := by
  unfold between Percolator.Core.Proofs.MakerIsSafe.Example.chain Chain.acctOrEmpty
  rw [WitnessAuto.mkChain_accts, WitnessAuto.mkChain_accts, List.find?_cons, miss other]

theorem start_same (who k : Pubkey) (other : k ≠ key 41) : (start who).acctOrEmpty k = between.acctOrEmpty k := by
  have first : ((blankBook who).key == k) = false := miss other
  have ctx : ∀ d, ((Percolator.Core.Audit.TradeOp23.Example.ctx d).key == k) = false := fun _ => miss other
  unfold start listed between Chain.acctOrEmpty
  rw [WitnessAuto.mkChain_accts, WitnessAuto.mkChain_accts, List.find?_cons, first]
  simp only [accountsWith, List.cons_append, List.find?_cons, ctx]

/-! ### The history: the program gets the account, `InitBook`, two `PlaceOrder` -/

theorem assigned : EntryStep dep (start systemProgId) (.other systemProgId) (start (key 40)) := by
  refine EntryStep.other (by decide) ?_ rfl
  have head : ∀ who, (start who).accts (key 41) = some (blankBook who) := fun _ => rfl
  have rest : ∀ who k, k ≠ key 41 → (start who).accts k = (start systemProgId).accts k := fun who k h => by
    have one : ((blankBook who).key == k) = false := miss h
    have two : ((blankBook systemProgId).key == k) = false := miss h
    simp only [start, listed, WitnessAuto.mkChain_accts, List.find?_cons, one, two]
  refine ⟨Nat.le_refl _, fun k a found notSystem => ?_, fun target k a' _ before found owned i _ => ?_,
    fun h => absurd h (by decide)⟩
  · by_cases h : k = key 41
    · subst h
      cases Option.some.inj ((head _).symm.trans found)
      exact absurd rfl notSystem
    · exact ⟨a.lamports, Nat.le_refl _, (rest _ k h).trans found⟩
  · by_cases h : k = key 41
    · subst h
      cases Option.some.inj ((head _).symm.trans found)
      change byteArrayRead ⟨⟨List.replicate 896 0⟩⟩ i = 0
      unfold byteArrayRead
      split
      · exact List.getElem_replicate ..
      · rfl
    · rw [rest _ k h] at found
      rcases before with none | ⟨a, was, other⟩
      · rw [none] at found; cases found
      · cases Option.some.inj (was.symm.trans found)
        exact absurd owned other

theorem starts_new : StartsNew dep.progId (start systemProgId) := by
  have all : ∀ x ∈ listed systemProgId, (x.key = key 41 ∨ x.owner ≠ key 40) ∧ x.lamports ≠ 0 := by decide +kernel
  refine ⟨fun k => ?_, fun k a found => ?_⟩
  · by_cases h : k = key 41
    · subst h
      show systemProgId ≠ key 40
      decide
    unfold Chain.acctOrEmpty start
    rw [WitnessAuto.mkChain_accts]
    cases found : (listed systemProgId).find? (fun a => a.key == k) with
    | none => show systemProgId ≠ key 40; decide
    | some a =>
      have is : a.key = k := beq_iff_eq.mp (List.find?_some found :)
      exact (all a (List.mem_of_find?_eq_some found)).1.resolve_left (is ▸ h)
  · rw [start, WitnessAuto.mkChain_accts] at found
    exact (all a (List.mem_of_find?_eq_some found)).2

/-- A call that writes only the data of the book's account leaves every other account and the clock. -/
theorem after_call {op : UInt8} {n : Nat} (d : Attempt LimitBook.entry op n) (ok : d.ok)
    (book : AttemptAccount ByteArray) (is : book.key = key 41) (new : book.new = d.after.acctOrEmpty (key 41))
    (changed : book.OnlyDataChanges) (old : book.old = d.c.acctOrEmpty (key 41))
    (only : d.OnlyChanges [book.key]) :
    (∀ k, k ≠ key 41 → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) ∧
      d.committed.acctOrEmpty (key 41) = { d.c.acctOrEmpty (key 41) with data := book.new.data } ∧
      book.new.data.size = (d.c.acctOrEmpty (key 41)).data.size ∧ d.committed.sysvars = d.c.sysvars := by
  obtain ⟨live, eq, size⟩ := changed
  have stays : (d.after.acctOrEmpty (key 41)).lamports ≠ 0 := by
    rw [← new, eq]
    exact live
  have committed := Percolator.Declared.committed_after d ok (key 41) stays
  refine ⟨fun k h => only k (by simpa [is] using h), ?_, old ▸ size, ?_⟩
  · rw [← committed, ← new, ← old]
    exact eq
  · obtain ⟨post, run, accepted⟩ := ok
    unfold Attempt.committed
    rw [d.result_of_run run accepted]
    rfl

def initCall : Init where
  c := start (key 40)
  pid := key 40
  sg := [key 41, key 31]
  ix := ⟨#[0]⟩
  metas := [⟨key 41, true⟩, ⟨key 31, false⟩, ⟨key 1, false⟩, ⟨key 10, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    refine bounds_of (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem init_allowed : initCall.Allowed := by
  refine ⟨rfl, by change [key 41, key 31, key 1, key 10].Nodup; decide, ?_, ?_, ?_, ?_, ?_⟩
  · change key 41 ∈ [key 41, key 31]; decide
  · change key 31 ∈ [key 41, key 31]; decide
  · change metaIsWritable initCall.metas (key 41) = true; decide
  · exact ⟨by decide +kernel, rfl, List.length_replicate .., by decide +kernel⟩
  · exact ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

/-- A sell of 5 at 101 in market `market`, into slot `slot`. -/
def placeData (slot : UInt8) (market : UInt64) : ByteArray :=
  ⟨#[1, slot, 0, 0, 0, 0xFF] ++ (u64ToLeBytes market).toArray ++ (u64ToLeBytes 101000000).toArray ++
    (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 5000000).toArray ++ (u64ToLeBytes 0).toArray ++
    (u64ToLeBytes 0).toArray⟩

def order (slot : UInt8) (market : UInt64) : Order := Place.order (Request.readBytes (placeData slot market))

/-- The book's account as a history leaves it: its orders, and everything else as the Core example has it. -/
structure BookAt (c : Chain) (s : Orders) : Prop where
  reached : Reached LimitBook.entry dep c
  frame : ∀ k, k ≠ key 41 → c.acctOrEmpty k = (start (key 40)).acctOrEmpty k
  clock : c.sysvars = (start (key 40)).sysvars
  account : ∃ data, data.size = 896 ∧ byteArrayReadU32 data 0 = Head.marker ∧
    c.acctOrEmpty (key 41) = ⟨key 41, key 40, 1, data, false⟩
  head : (view (c.acctOrEmpty (key 41)).data).head.owner = key 31 ∧
    (view (c.acctOrEmpty (key 41)).data).head.percolatorProg = key 1 ∧
    (view (c.acctOrEmpty (key 41)).data).head.dex = key 10 ∧
    (view (c.acctOrEmpty (key 41)).data).head.seq = 0
  orders : ∀ n < 8, (view (c.acctOrEmpty (key 41)).data).order n = s n

theorem isBook {c : Chain} {s : Orders} (at_ : BookAt c s) : IsBook (c.acctOrEmpty (key 41)) (key 40) := by
  obtain ⟨data, size, marker, is⟩ := at_.account
  rw [is]
  exact ⟨show (1 : UInt64) ≠ 0 by decide, rfl, size, marker⟩

theorem history : ∃ c s, BookAt c s ∧ s 0 = order 0 1 ∧ s 1 = order 1 2 ∧ ∀ n, n ≠ 0 → n ≠ 1 → s n = empty := by
  have before : Reached LimitBook.entry dep (start (key 40)) :=
    ⟨rfl, by decide, start systemProgId, _, starts_new, .entry assigned (.nil _)⟩
  -- `InitBook`
  have ok1 : initCall.ok := works.1 _ init_allowed
  obtain ⟨effect1, data1, only1⟩ := effects.1 _ ok1
  obtain ⟨frame1, book1, size1, clock1⟩ := after_call initCall ok1 initCall.book rfl rfl data1 rfl only1
  obtain ⟨marker1, head1, empty1, -⟩ := effect1
  have first : BookAt initCall.committed (fun _ => empty) := by
    have account : initCall.committed.acctOrEmpty (key 41) =
        ⟨key 41, key 40, 1, initCall.book.new.data, false⟩ := by
      rw [book1]
      rfl
    have data : (initCall.committed.acctOrEmpty (key 41)).data = initCall.book.new.data := by rw [account]
    refine ⟨?_, frame1, clock1, ⟨_, size1.trans (List.length_replicate ..), marker1, account⟩, ?_, ?_⟩
    · exact ⟨rfl, by decide, start systemProgId, _, starts_new,
        .entry assigned (.entry (stepped (dep := dep) rfl initCall rfl (fun _ => ⟨trivial, id⟩) ok1) (.nil _))⟩
    · rw [data, head1]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [data]
      exact empty1
  -- `PlaceOrder`, twice
  have place : ∀ (c : Chain) (s : Orders) (slot : UInt8) (market : UInt64), BookAt c s → slot.toNat < 8 →
      (s slot.toNat).active = 0 → (Request.readBytes (placeData slot market)).slot = slot →
      (Request.readBytes (placeData slot market)).link = NONE →
      GoodParams (Request.readBytes (placeData slot market)) →
      (∃ history, HistoryPath (EntryStep dep) (start systemProgId) history c ∧
        ∀ c' more, HistoryPath (EntryStep dep) c more c' →
          HistoryPath (EntryStep dep) (start systemProgId) (history ++ more) c') →
      ∃ c', BookAt c' (Audit.set s slot.toNat (order slot market)) ∧
        ∃ history, HistoryPath (EntryStep dep) (start systemProgId) history c' ∧
        ∀ c'' more, HistoryPath (EntryStep dep) c' more c'' →
          HistoryPath (EntryStep dep) (start systemProgId) (history ++ more) c'' := by
    intro c s slot market at_ small free slotIs link good ⟨history, path, extend⟩
    obtain ⟨data, size, marker, account⟩ := at_.account
    have length : (placeData slot market).size = 54 := by simp [placeData, ByteArray.size, u64ToLeBytes]
    have opcode : byteArrayRead (placeData slot market) 0 = 1 := by
      unfold byteArrayRead
      rw [dite_eq_left (show 0 < (placeData slot market).size by omega)]
      simp [placeData, u64ToLeBytes]
      rfl
    have fits : AgaveTxBounds c [⟨key 41, true⟩, ⟨key 31, false⟩] [key 31] (placeData slot market) := by
      have owner : c.acctOrEmpty (key 31) = (start (key 40)).acctOrEmpty (key 31) := at_.frame _ (by decide)
      have sizes : (c.acctOrEmpty (key 41)).data.size = 896 ∧ (c.acctOrEmpty (key 31)).data.size = 0 := by
        rw [account, owner]
        exact ⟨size, by decide +kernel⟩
      refine (TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by rw [length]; decide) fun m hm => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [sizes.1]; decide
      · rw [sizes.2]; decide
    let d : Place := ⟨c, key 40, [key 31], placeData slot market, [⟨key 41, true⟩, ⟨key 31, false⟩],
      defaultCpiHandler, [], fun _ _ => none, Nat.le_refl 2, fits, ⟨by rw [length]; decide, opcode⟩,
      defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil⟩
    have allowed : d.Allowed := by
      refine ⟨rfl, by change [key 41, key 31].Nodup; decide, by change 54 ≤ (placeData slot market).size; omega,
        ⟨?_, ?_, isBook at_, at_.head.1⟩, ?_, good, fun linked => absurd link linked⟩
      · change key 31 ∈ [key 31]; decide
      · change metaIsWritable [⟨key 41, true⟩, ⟨key 31, false⟩] (key 41) = true; decide
      · change (Request.readBytes (placeData slot market)).slot.toNat < 8
        rw [slotIs]
        exact small
    have ok : d.ok := works.2.2.2.1 _ allowed
    obtain ⟨effect, changed, only⟩ := effects.2.1 _ ok
    obtain ⟨frame, book, size2, clock⟩ := after_call d ok d.book rfl rfl changed rfl only
    obtain ⟨marker2, head, -, orders⟩ := effect
    have new : (d.committed.acctOrEmpty (key 41)).data = d.book.new.data := by rw [book]
    have path' : ∀ c' more, HistoryPath (EntryStep dep) d.committed more c' →
        HistoryPath (EntryStep dep) (start systemProgId)
          (history ++ .ours d.metas d.sg d.ix d.calls :: more) c' := fun c' more rest =>
      extend _ _ (.entry (stepped (dep := dep) rfl d rfl (fun _ => ⟨trivial, id⟩) ok) rest)
    refine ⟨d.committed, ⟨?_, fun k h => (frame k h).trans (at_.frame k h), clock.trans at_.clock,
      ⟨d.book.new.data, size2.trans (account ▸ size), marker2.trans (by
        change byteArrayReadU32 (c.acctOrEmpty (key 41)).data 0 = _
        rw [account]
        exact marker), ?_⟩, ?_, ?_⟩,
      _, path' _ _ (.nil _), fun c'' more rest => by
        rw [List.append_assoc]
        exact path' _ _ rest⟩
    · exact ⟨rfl, by decide, start systemProgId, _, starts_new, path' _ _ (.nil _)⟩
    · rw [book]
      change { c.acctOrEmpty (key 41) with data := d.book.new.data } = _
      rw [account]
    · have old : d.book.old.data = (c.acctOrEmpty (key 41)).data := rfl
      rw [new, head, old]
      exact at_.head
    · intro n hn
      have old : (view d.book.old.data).order n = s n := at_.orders n hn
      have was : (view d.book.old.data).order slot.toNat = s slot.toNat := at_.orders _ small
      have none_ : linkedBack (view d.book.old.data).order slot.toNat = none := by
        unfold linkedBack
        refine ite_eq_right fun c => c.1 ?_
        rw [was]
        exact free
      have req : d.req = Request.readBytes (placeData slot market) := rfl
      rw [new, orders n hn]
      simp only [req, link, ite_true, slotIs, Audit.set, removed, none_, order]
      split
      · rfl
      · exact old
  obtain ⟨c2, second, path2⟩ := place _ _ 0 1 first (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold GoodParams; decide +kernel)
    ⟨_, .entry assigned (.entry (stepped (dep := dep) rfl initCall rfl (fun _ => ⟨trivial, id⟩) ok1) (.nil _)),
      fun _ _ rest =>
        .entry assigned (.entry (stepped (dep := dep) rfl initCall rfl (fun _ => ⟨trivial, id⟩) ok1) rest)⟩
  obtain ⟨c3, third, -⟩ := place _ _ 1 2 second (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold GoodParams; decide +kernel) path2
  refine ⟨c3, _, third, rfl, rfl, fun n h0 h1 => ?_⟩
  change (if n = 1 then _ else if n = 0 then _ else empty) = empty
  rw [ite_eq_right h1, ite_eq_right h0]

end Percolator.LimitBook.Audit.Trade.Example
