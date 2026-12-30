import LeanSVM.Verify.WitnessAuto
import Percolator.Matchers.Proofs.LimitPromises

/-! # One history with a quote: `InitBook`, `PlaceOrder`, `Quote` -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.Declared

abbrev pid : Pubkey := ⟨1, 0, 0, 0⟩
abbrev book : Pubkey := ⟨2, 0, 0, 0⟩
abbrev owner : Pubkey := ⟨3, 0, 0, 0⟩
abbrev percolator : Pubkey := ⟨4, 0, 0, 0⟩
abbrev dex : Pubkey := ⟨5, 0, 0, 0⟩
abbrev portfolio : Pubkey := ⟨6, 0, 0, 0⟩

def patch (buf : List UInt8) (off : Nat) (val : List UInt8) : List UInt8 :=
  buf.take off ++ val ++ buf.drop (off + val.length)

def bookAcct (who : Pubkey) : ChainAcct := ⟨book, who, 1, ⟨⟨List.replicate 896 0⟩⟩, false⟩

def dexAcct : ChainAcct :=
  ⟨dex, percolator, 1, ⟨⟨patch (List.replicate Rec.Dex.size.toNat 0) 0 (u32ToLeBytes Rec.Dex.marker)⟩⟩, false⟩

def portfolioAcct : ChainAcct :=
  let b := patch (List.replicate Rec.Portfolio.accountSize.toNat 0) 0 (u32ToLeBytes Rec.Portfolio.marker)
  let b := patch b Rec.Portfolio.dexOff.toNat (pubkeyToBytes dex)
  let b := patch b Rec.Portfolio.ownerOff.toNat (pubkeyToBytes owner)
  ⟨portfolio, percolator, 1, ⟨⟨patch b Rec.Portfolio.matcherCtxOff.toNat (pubkeyToBytes book)⟩⟩, false⟩

/-- The instructions account while Percolator's `TradeWithMatcher` runs, naming this DEX, portfolio and book. -/
def sysvarAcct : ChainAcct :=
  let b := patch (List.replicate 330 0) 0 [1, 0, 4, 0]
  let b := patch b 4 [8, 0]
  let b := patch b (4 + 3) (pubkeyToBytes dex)
  let b := patch b (4 + 102) (pubkeyToBytes portfolio)
  let b := patch b (4 + 168) (pubkeyToBytes book)
  let b := patch b (4 + 2 + 8 * 33) (pubkeyToBytes percolator)
  let b := patch b (4 + 34 + 8 * 33) [20, 0, 23]
  ⟨instructionsAccount, ⟨9, 0, 0, 0⟩, 1, ⟨⟨b⟩⟩, false⟩

def chain (who : Pubkey) : Chain := WitnessAuto.mkChain 10 [bookAcct who, dexAcct, portfolioAcct, sysvarAcct]

def dep : Deployment := Deployment.anyone pid entry (fun _ => False) (fun _ => False)

/-- Percolator's request: the taker buys up to 300 of market 1, mark 1_000_000, band 5 percent. -/
def quoteData : ByteArray :=
  ⟨#[2, 1] ++ (List.replicate 6 0).toArray ++ (u64ToLeBytes 77).toArray ++ #[1, 0, 0, 0, 0, 0, 0, 0] ++
    (u64ToLeBytes 1).toArray ++ (u64ToLeBytes 300).toArray ++ (u64ToLeBytes 1000000).toArray ++
    (u64ToLeBytes 500).toArray ++ (u64ToLeBytes 0).toArray⟩

/-- A limit order: sell 500 of market 1 at 1_000_000. -/
def placeData : ByteArray :=
  ⟨#[1, 0, 0, 0, 0, 0xFF] ++ (u64ToLeBytes 1).toArray ++ (u64ToLeBytes 1000000).toArray ++
    (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 500).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 0).toArray⟩

/-- What a later instruction needs of a chain: the accounts that it names are as in `old`, except for data of the
same length. -/
def Same (old new : Chain) : Prop :=
  ∀ k, ∃ data, new.acctOrEmpty k = { old.acctOrEmpty k with data } ∧ data.size = (old.acctOrEmpty k).data.size

theorem specs_same {c c' : Chain} (same : Same c c') (all : List TxAccMeta) (sg : List Pubkey) :
    ∀ (ms : List TxAccMeta) (seen : List Pubkey),
      txAccSpecsAux c' all sg seen ms = txAccSpecsAux c all sg seen ms := by
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m rest ih =>
    intro seen
    obtain ⟨data, eq, size⟩ := same m.key
    simp only [txAccSpecsAux, ih, eq, size]

theorem bounds_same {c c' : Chain} (same : Same c c') {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (small : AgaveTxBounds c ms sg ix) : AgaveTxBounds c' ms sg ix := by
  obtain ⟨count, sizes, total⟩ := small
  refine ⟨count, fun m hm => ?_, ?_⟩
  · obtain ⟨data, eq, size⟩ := same m.key
    rw [eq]
    change data.size + _ < _
    rw [size]
    exact sizes m hm
  · unfold txAccSpecs at total ⊢
    rw [specs_same same]
    exact total

theorem bounds_of {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (count : ms.length ≤ 255) (sizes : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (total : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size + 32 < 2 ^ 64) :
    AgaveTxBounds c ms sg ix := ⟨count, sizes, total⟩

/-- A successful instruction is an entry of the history. -/
theorem stepped {dep : Deployment} {op : UInt8} {n : Nat} (runs : dep.entrypoint = entry)
    (d : Attempt entry op n) (ours : d.pid = dep.progId)
    (keys : ∀ k, dep.userSigns k ∧ ¬ dep.isOffCurve k) (ok : d.ok) :
    EntryStep dep d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed; rw [d.result_of_run run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls; rw [d.result_of_run run accepted]
  rw [committed, calls]
  refine EntryStep.ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) ?_
    (fun k _ => Or.inl (keys k)) d.fits d.unlinked ?_ rfl
    (by rw [← ours]; exact accepted)
  · show CpiPolicyNested dep.progId d.cpi
    exact ours ▸ d.policy
  · rw [runs]
    show entry ACC_MEM_LO { serializeTxWithCpi d.c d.metas d.sg d.ix dep.progId d.cpi with
        linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } = _
    rw [← ours]
    exact run

/-- After a successful call that writes only the book's data, later calls find the accounts as before. -/
theorem same_after {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (acct : AttemptAccount ByteArray) (isBook : acct.key = book) (new : acct.new = d.after.acctOrEmpty book)
    (old : acct.old = d.c.acctOrEmpty book) (data : acct.OnlyDataChanges) (only : d.OnlyChanges [acct.key]) :
    Same d.c d.committed ∧ d.committed.acctOrEmpty book = acct.new := by
  obtain ⟨live, eq, size⟩ := data
  have stays : (d.after.acctOrEmpty book).lamports ≠ 0 := by
    rw [← new, eq]; exact live
  have after := committed_after d ok book stays
  refine ⟨fun k => ?_, by rw [← after, new]⟩
  by_cases h : k = book
  · subst h
    refine ⟨acct.new.data, ?_, ?_⟩
    · rw [← after, ← new, ← old]; exact eq
    · rw [← old]; exact size
  · refine ⟨(d.c.acctOrEmpty k).data, ?_, rfl⟩
    rw [only k (by simpa [isBook] using h)]

/-- The program gets the book account, zeroed. -/
theorem assigned : EntryStep dep (chain systemProgId) (.other systemProgId) (chain pid) := by
  refine EntryStep.other (by decide) ?_ rfl
  have head : ∀ who, (chain who).accts book = some (bookAcct who) := fun _ => rfl
  have rest : ∀ who k, k ≠ book → (chain who).accts k = (chain systemProgId).accts k := fun who k h => by
    have miss : ((bookAcct who).key == k) = false := beq_false_of_ne (fun e => h e.symm)
    have miss' : ((bookAcct systemProgId).key == k) = false := beq_false_of_ne (fun e => h e.symm)
    simp only [chain, WitnessAuto.mkChain_accts, List.find?_cons, miss, miss']
  refine ⟨Nat.le_refl _, fun k a found notSystem => ?_, fun target k a' _ before found owned i _ => ?_,
    fun h => absurd h (by decide)⟩
  · by_cases h : k = book
    · subst h
      cases Option.some.inj ((head _).symm.trans found)
      exact absurd rfl notSystem
    · exact ⟨a.lamports, Nat.le_refl _, (rest _ k h).trans found⟩
  · by_cases h : k = book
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

/-- No account belongs to the program before it is given the book. -/
theorem fresh (k : Pubkey) : ((chain systemProgId).acctOrEmpty k).owner ≠ dep.progId := by
  unfold Chain.acctOrEmpty chain
  rw [WitnessAuto.mkChain_accts]
  cases found : [bookAcct systemProgId, dexAcct, portfolioAcct, sysvarAcct].find? (fun a => a.key == k) with
  | none => show systemProgId ≠ pid; decide
  | some a =>
    have member := List.mem_of_find?_eq_some found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

/-- A history can start here: every account has lamports. -/
theorem starts_new : StartsNew dep.progId (chain systemProgId) := by
  refine ⟨fresh, fun k a found => ?_⟩
  rw [chain, WitnessAuto.mkChain_accts] at found
  have all : ∀ x ∈ [bookAcct systemProgId, dexAcct, portfolioAcct, sysvarAcct], x.lamports ≠ 0 := by decide +kernel
  exact all a (List.mem_of_find?_eq_some found)

def initCall : Init where
  c := chain pid
  pid := pid
  sg := [book, owner]
  ix := ⟨#[0]⟩
  metas := [⟨book, true⟩, ⟨owner, false⟩, ⟨percolator, false⟩, ⟨dex, false⟩]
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
  refine ⟨rfl, by change [book, owner, percolator, dex].Nodup; decide, ?_, ?_, ?_, ?_, ?_⟩
  · change book ∈ [book, owner]; decide
  · change owner ∈ [book, owner]; decide
  · change metaIsWritable initCall.metas book = true; decide
  · exact ⟨by decide +kernel, rfl, List.length_replicate .., by decide +kernel⟩
  · exact ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem someQuote : Audit.SomeQuote := by
  have ok1 : initCall.ok := works.1 _ init_allowed
  obtain ⟨effect1, data1, only1⟩ := effects.1 _ ok1
  obtain ⟨same1, book1⟩ := same_after initCall ok1 initCall.book rfl rfl rfl data1 only1
  obtain ⟨marker1, head1, empty1, _⟩ := effect1
  -- `PlaceOrder`
  let placeCall : Place :=
    { c := initCall.committed, pid := pid, sg := [owner], ix := placeData,
      metas := [⟨book, true⟩, ⟨owner, false⟩], cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none,
      enough := Nat.le_refl 2
      fits := bounds_same same1 (bounds_of (by decide) (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> decide +kernel) (by decide +kernel))
      opcode := by decide
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }
  have old2 : placeCall.book.old = initCall.book.new := book1
  have book2 : IsBook placeCall.book.old pid := by
    rw [old2]
    obtain ⟨live, eq, size⟩ := data1
    refine ⟨?_, ?_, ?_, marker1⟩
    · rw [eq]; exact live
    · rw [eq]; rfl
    · rw [size]; exact List.length_replicate ..
  have allowed2 : placeCall.Allowed := by
    refine ⟨rfl, by change [book, owner].Nodup; decide, by change 54 ≤ placeData.size; decide,
      ⟨?_, ?_, book2, ?_⟩, ?_, ?_, ?_⟩
    · change owner ∈ [owner]; decide
    · change metaIsWritable [⟨book, true⟩, ⟨owner, false⟩] book = true; decide
    · rw [old2, head1]; rfl
    · change (Request.readBytes placeData).slot.toNat < 8; decide +kernel
    · change GoodParams (Request.readBytes placeData); unfold GoodParams; decide +kernel
    · intro linked
      exact absurd (show (Request.readBytes placeData).link = NONE by decide +kernel) linked
  have ok2 : placeCall.ok := works.2.2.2.1 _ allowed2
  obtain ⟨effect2, data2, only2⟩ := effects.2.1 _ ok2
  obtain ⟨same2, book3⟩ := same_after placeCall ok2 placeCall.book rfl rfl rfl data2 only2
  obtain ⟨marker2, head2, _, orders2⟩ := effect2
  -- `Quote`
  let quoteCall : Quoting :=
    { c := placeCall.committed, pid := pid, sg := [], ix := quoteData,
      metas := [⟨book, true⟩, ⟨portfolio, false⟩, ⟨instructionsAccount, false⟩], cpi := defaultCpiHandler,
      linked := [], returns := fun _ _ => none, enough := Nat.le_refl 3
      fits := bounds_same same2 (bounds_same same1 (bounds_of (by decide) (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> decide +kernel) (by decide +kernel)))
      opcode := by decide
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }
  have old3 : quoteCall.book.old = placeCall.book.new := book3
  have book4 : IsBook quoteCall.book.old pid := by
    rw [old3]
    obtain ⟨live, eq, size⟩ := data2
    refine ⟨?_, ?_, ?_, marker2.trans book2.2.2.2⟩
    · rw [eq]; exact live
    · rw [eq]; exact book2.2.1
    · rw [size]; exact book2.2.2.1
  have head3 : (view quoteCall.book.old.data).head = (view initCall.book.new.data).head := by
    rw [old3, head2, old2]
  have others : ∀ k, k ≠ book → quoteCall.c.acctOrEmpty k = (chain pid).acctOrEmpty k := fun k h => by
    have one : k ∉ [initCall.book.key] := fun m => h (List.mem_singleton.1 m)
    have two : k ∉ [placeCall.book.key] := fun m => h (List.mem_singleton.1 m)
    exact (only2 k two).trans (only1 k one)
  have pfl : quoteCall.portfolio.old = portfolioAcct := others portfolio (by decide)
  have sys : quoteCall.sysvar.old = sysvarAcct := others instructionsAccount (by decide)
  have rows : quoteCall.rows = [MatcherRequest.row quoteData 0] := rfl
  have band : ∀ a ∈ quoteCall.rows, a.bandBps ≤ BPS_DEN := by
    rw [rows]
    intro a ha
    rw [List.mem_singleton.1 ha]
    decide +kernel
  have slot : placeCall.req.slot.toNat = 0 := by
    change (Request.readBytes placeData).slot.toNat = 0; decide +kernel
  have link : placeCall.req.link = NONE := by
    change (Request.readBytes placeData).link = NONE; decide +kernel
  have first : (view quoteCall.book.old.data).order 0 = Place.order placeCall.req := by
    rw [old3, orders2 0 (by decide)]
    simp only [link, ite_true, slot, Audit.set]
  have rest : ∀ k < 8, k ≠ 0 → ((view quoteCall.book.old.data).order k).active = 0 := by
    intro k small other
    rw [old3, orders2 k small]
    have was : ∀ n < 8, (view placeCall.book.old.data).order n = empty := fun n h => by
      rw [old2]; exact empty1 n h
    have none_ : linkedBack (view placeCall.book.old.data).order 0 = none := by
      unfold linkedBack
      refine ite_eq_right fun c => c.1 ?_
      rw [was 0 (by decide)]
      decide +kernel
    simp only [link, ite_true, slot, Audit.set, other, ite_false, removed, none_]
    rw [was k small]
    decide +kernel
  have can : CanAnswer quoteCall.c.slot (Place.order (Request.readBytes placeData))
      (MatcherRequest.row quoteData 0) 1000000 := by
    unfold CanAnswer
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
      by decide +kernel, fun h => absurd (by decide +kernel) h, by decide +kernel,
      fun h => absurd (by decide +kernel) h, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
      fun h => absurd (by decide +kernel) h, fun h => absurd h (by decide +kernel)⟩
    unfold Price
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨by decide +kernel, by decide +kernel⟩
  have only_ : ∀ p, CanAnswer quoteCall.c.slot (Place.order (Request.readBytes placeData))
      (MatcherRequest.row quoteData 0) p → p = 1000000 := by
    intro p other
    have price := other.2.2.2.2.2.2.2.2.1
    unfold Price at price
    rw [ite_eq_left (by decide +kernel)] at price
    exact price.2.trans (by decide +kernel)
  have allowed3 : quoteCall.Allowed := by
    refine ⟨rfl, by change [book, portfolio, instructionsAccount].Nodup; decide,
      by change 1 ≤ 1; decide, by change 1 ≤ 8; decide, by change 16 + 1 * 48 ≤ quoteData.size; decide,
      ?_, book4, ?_, ?_⟩
    · change metaIsWritable [⟨book, true⟩, ⟨portfolio, false⟩, ⟨instructionsAccount, false⟩] book = true; decide
    · have h : (view quoteCall.book.old.data).head.owner = owner ∧
          (view quoteCall.book.old.data).head.percolatorProg = percolator ∧
          (view quoteCall.book.old.data).head.dex = dex := by
        rw [head3, head1]
        exact ⟨rfl, rfl, rfl⟩
      unfold Quoting.FromPercolator
      simp only [h.1, h.2.1, h.2.2, pfl, sys]
      refine ⟨⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
        by decide +kernel, by change _ = book; decide +kernel, rfl, ?_⟩
      change CallerIs sysvarAcct.data percolator dex portfolio book
      unfold CallerIs
      decide +kernel
    · refine ⟨[⟨1000000, 300⟩], filled quoteCall.c.slot (shrunk (view quoteCall.book.old.data).order 0 300
        (MatcherRequest.row quoteData 0).makerContracts) 0 300, ?_⟩
      rw [rows]
      refine ⟨_, ⟨by decide +kernel, by decide +kernel, by decide +kernel, 0, by decide, ?_, ?_, ?_,
        by decide, rfl⟩, rfl⟩
      · rw [first]
        exact can
      · intro k small p answers
        by_cases zero : k = 0
        · subst zero
          rw [first] at answers
          rw [only_ p answers]
          exact ⟨by unfold Better; split <;> exact Nat.lt_irrefl _, fun _ => Nat.le_refl _⟩
        · exact absurd (rest k small zero) answers.1
      · rw [first]
        change (300 : UInt64) = min (MatcherRequest.row quoteData 0).qty
          (mostFor (Place.order (Request.readBytes placeData)) (MatcherRequest.row quoteData 0))
        decide +kernel
  have reached : Reached entry dep quoteCall.c :=
    ⟨rfl, by decide, chain systemProgId, _, starts_new,
      .entry assigned (.entry (stepped (dep := dep) rfl initCall rfl (fun _ => ⟨trivial, id⟩) ok1)
      (.entry (stepped (dep := dep) rfl placeCall rfl (fun _ => ⟨trivial, id⟩) ok2) (.nil _)))⟩
  have ok3 : quoteCall.ok := quoteWorks dep quoteCall reached rfl band allowed3
  obtain ⟨slot_, attributed, _⟩ := limitAndSize quoteCall ok3
  exact ⟨dep, quoteCall, reached, rfl, band, allowed3, ok3, 0, by change 0 < 1; decide,
    (attributed 0 (by change 0 < 1; decide)).2.2.1⟩

end Percolator.LimitBook.Proofs.Example
