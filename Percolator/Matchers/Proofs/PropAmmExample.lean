import Percolator.Matchers.Proofs.PropAmmHistory
import Percolator.Matchers.Proofs.PropAmmQuote

/-! # A context set up from a blank account: the premises of the history sentence, and a trade after a note -/
set_option autoImplicit false

namespace Percolator.PropAmm.Proofs.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.PropAmm Percolator.PropAmm.Audit Percolator.PropAmm.Proofs

def dep : Deployment := Deployment.anyone progKey entry (fun _ => False) (fun _ => False)

private theorem stepped {op : UInt8} {n : Nat} (d : Attempt entry op n) (ours : d.pid = progKey) (ok : d.ok) :
    EntryStep dep d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [committed, calls]
  refine EntryStep.ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) ?_
    (fun k _ => Or.inl ⟨trivial, id⟩) d.fits d.unlinked ?_ rfl
    (by rw [show dep.progId = d.pid from ours.symm]; exact accepted)
  · show CpiPolicyNested progKey d.cpi
    exact ours ▸ d.policy
  · show entry ACC_MEM_LO { serializeTxWithCpi d.c d.metas d.sg d.ix progKey d.cpi with
        linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } = _
    rw [← ours]
    exact run

private theorem set_up : setup.ok := init_works setup setup_allowed

def adapterKey : Pubkey := ⟨9, 9, 9, 9⟩

/-- What `InitPropAmm` left of the context. -/
structure Fresh (a : ChainAcct) : Prop where
  context : IsContext a progKey
  owner : (view a.data).owner = ownerKey
  halfSpread : (view a.data).halfSpreadBps = 2
  impact : (view a.data).impactBps = 0
  maxFill : (view a.data).maxFillQty = 100
  paused : (view a.data).paused = 0
  count : (view a.data).allowedCount = 1
  market : marketOf a.data 0 = 7
  maxAge : (view a.data).maxAge = 60
  maxConf : (view a.data).maxConfBps = 100
  rate : (view a.data).staleCentiBps = 50
  program : (view a.data).adapterProg = ⟨8, 8, 8, 8⟩
  adapter : adapterOf a.data 0 = adapterKey
  noted : notedPrice a.data 0 = 0
  size : a.data.size = 776

/-- The settings of an `InitPropAmm`, by value. -/
structure Asked (i : Audit.Init) : Prop where
  owner : i.owner.key = ownerKey
  halfSpread : i.halfSpread = 2
  impact : i.impact = 0
  maxFill : i.maxFill = 100
  paused : i.paused = 0
  count : i.count = 1
  market : i.market 0 = 7
  maxAge : i.maxAge = 60
  maxConf : i.maxConf = 100
  rate : i.staleCentiBps = 50
  program : i.adapterProg = ⟨8, 8, 8, 8⟩
  adapter : i.adapter 0 = adapterKey

/-- What such a call leaves of a blank account. -/
theorem init_leaves (i : Audit.Init) (ok : i.ok) (asked : Asked i) (old : i.context.old = blankAcct)
    : Fresh (i.committed.acctOrEmpty i.context.key) := by
  obtain ⟨effect, data, -⟩ := initEffect i ok
  obtain ⟨marker, state, -, arrays⟩ := effect
  obtain ⟨live, same, size⟩ := data
  have lives : (i.context.new).lamports ≠ 0 := by
    rw [same, old]
    change (1 : UInt64) ≠ 0
    decide
  have after : i.context.new = i.committed.acctOrEmpty i.context.key := i.after_survivor ok lives
  rw [after] at marker state same size arrays
  rw [old] at same size
  have long : (i.committed.acctOrEmpty i.context.key).data.size = 776 := size.trans List.length_replicate
  have context : IsContext (i.committed.acctOrEmpty i.context.key) progKey := by
    refine ⟨?_, ?_, long, marker⟩
    · rw [same]
      change (1 : UInt64) ≠ 0
      decide
    · rw [same]
      rfl
  obtain ⟨isAdapter, noted, -, -⟩ := arrays 0 (by decide)
  refine ⟨context, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, isAdapter.trans asked.adapter, noted, long⟩
  · rw [state]
    exact asked.owner
  · rw [state]
    exact asked.halfSpread
  · rw [state]
    exact asked.impact
  · rw [state]
    exact asked.maxFill
  · rw [state]
    exact asked.paused
  · rw [state]
    exact asked.count
  · exact (congrArg Context.market0 state).trans asked.market
  · rw [state]
    exact asked.maxAge
  · rw [state]
    exact asked.maxConf
  · rw [state]
    exact asked.rate
  · rw [state]
    exact asked.program

private theorem asked : Asked setup :=
  { owner := by decide +kernel, halfSpread := by decide +kernel, impact := by decide +kernel,
    maxFill := by decide +kernel, paused := by decide +kernel, count := by decide +kernel,
    market := by decide +kernel, maxAge := by decide +kernel, maxConf := by decide +kernel,
    rate := by decide +kernel, program := by decide +kernel, adapter := by decide +kernel }

/-- What `InitPropAmm` left: the context, and the other two accounts as they were. -/
private theorem set_up_left : Fresh (setup.committed.acctOrEmpty contextKey) ∧
    setup.committed.acctOrEmpty ownerKey = ownerAcct ∧ setup.committed.acctOrEmpty adapterKey = adapterAcct := by
  obtain ⟨-, -, only, -⟩ := initEffect setup set_up
  have other : ∀ k ∈ [ownerKey, adapterKey], k ∉ [setup.context.key] := by decide +kernel
  exact ⟨init_leaves setup set_up asked rfl, (only ownerKey (other _ (.head _))).trans rfl,
    (only adapterKey (other _ (.tail _ (.head _)))).trans rfl⟩

/-- Spread 20 bps now; the rest as before. -/
def secondIx : ByteArray :=
  ⟨⟨[1, 0, 0, 0] ++ u64ToLeBytes 20 ++ u64ToLeBytes 0 ++ u64ToLeBytes 100 ++ u64ToLeBytes 60 ++ u64ToLeBytes 100 ++
    u64ToLeBytes 50⟩⟩

private def second : Audit.Update where
  c := setup.committed
  pid := progKey
  sg := [ownerKey]
  ix := secondIx
  metas := [⟨contextKey, true⟩, ⟨ownerKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change (setup.committed.acctOrEmpty contextKey).data.size ≤ _
      rw [set_up_left.1.size]
      decide
    · change (setup.committed.acctOrEmpty ownerKey).data.size ≤ _
      rw [set_up_left.2.1]
      decide
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

private theorem second_ok : second.ok := by
  have old : second.context.old = setup.committed.acctOrEmpty contextKey := rfl
  refine update_works second ?_
  unfold Audit.Update.Allowed Attempt.Distinct NeverOverflows
  refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, old ▸ set_up_left.1.context, .head _, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  rw [old, set_up_left.1.owner]
  rfl

/-! ### A note, and some slots later a trade

The two calls are built over a chain `c` of which only the two accounts are known, so that nothing is run to prove
them. -/

/-- The chain `c` at a later slot and time. -/
def later (c : Chain) (slot unix : UInt64) : Chain := { c with slot := slot, unixTimestamp := unix }

theorem later_acct (c : Chain) (slot unix : UInt64) (k : Pubkey) :
    (later c slot unix).acctOrEmpty k = c.acctOrEmpty k := rfl

def noteCall (c : Chain) (context : (c.acctOrEmpty contextKey).data.size = 776)
    (adapter : c.acctOrEmpty adapterKey = adapterAcct) : Audit.Note where
  c := later c 11 1000
  pid := progKey
  sg := []
  ix := ⟨⟨[3, 0]⟩⟩
  metas := [⟨contextKey, true⟩, ⟨adapterKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change (c.acctOrEmpty contextKey).data.size ≤ _
      rw [context]
      decide
    · change (c.acctOrEmpty adapterKey).data.size ≤ _
      rw [adapter]
      decide +kernel
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

/-- What the adapter holds. -/
private theorem adapter_holds :
    IsRecord adapterAcct ⟨8, 8, 8, 8⟩ Oracle.Rec.Adapter.size Oracle.Rec.Adapter.marker := by
  refine ⟨?_, rfl, ?_, ?_⟩ <;> decide +kernel

theorem note_call_works (c : Chain) (fresh : Fresh (c.acctOrEmpty contextKey))
    (adapter : c.acctOrEmpty adapterKey = adapterAcct) :
    (noteCall c fresh.size adapter).ok ∧ (noteCall c fresh.size adapter).price = 1000000 ∧
      (noteCall c fresh.size adapter).time = 1000 ∧ (noteCall c fresh.size adapter).pyth = true := by
  generalize made : noteCall c fresh.size adapter = n
  have old : n.context.old = c.acctOrEmpty contextKey := made ▸ rfl
  have held : n.adapter.old = adapterAcct := by rw [← made]; exact adapter
  have index : n.index = 0 := by rw [← made]; rfl
  have before : n.adapter.before = Oracle.Rec.Adapter.readBytes adapterAcct.data :=
    congrArg (fun a : ChainAcct => Oracle.Rec.Adapter.readBytes a.data) held
  have price : n.price = 1000000 := by
    change n.adapter.before.basePrice = _
    rw [before]
    decide +kernel
  have time : n.time = 1000 := by
    change n.adapter.before.baseTime = _
    rw [before]
    decide +kernel
  have pyth : n.pyth = true := by
    change Percolator.OracleAdapter.usesUnixTime n.adapter.before.feedType = true
    rw [before]
    decide +kernel
  have settings : n.settings = view (c.acctOrEmpty contextKey).data := congrArg (fun a : ChainAcct => view a.data) old
  refine ⟨note_works n ?_, price, time, pyth⟩
  refine
    { accounts := ?_, length := ?_, context := ?_, listed := ?_, adapter := ?_, market := ?_, plain := ?_,
      live := ?_, price := ?_, conf := ?_, young := ?_, forward := ?_ }
  · rw [← made]
    unfold Attempt.Distinct
    exact ⟨rfl, show [contextKey, adapterKey].Nodup by decide +kernel⟩
  · rw [← made]
    exact Nat.le_refl 2
  · refine ⟨by rw [← made]; rfl, ?_⟩
    rw [old, show n.pid = progKey from made ▸ rfl]
    exact fresh.context
  · rw [index, settings, fresh.count]
    decide
  · rw [index, old, held, settings, fresh.adapter, fresh.program]
    exact ⟨made ▸ rfl, adapter_holds⟩
  · rw [before, index, old, fresh.market]
    decide +kernel
  · rw [before]
    decide +kernel
  · rw [before]
    decide +kernel
  · rw [price]
    decide
  · rw [before, settings, fresh.maxConf, price]
    decide +kernel
  · rw [pyth, time, settings, fresh.maxAge]
    have slot : n.c.slot = 11 := made ▸ rfl
    have unix : n.c.unixTimestamp = 1000 := made ▸ rfl
    rw [slot, unix]
    unfold Percolator.Oracles.Audit.AdapterRead.Young
    decide
  · rw [index, old]
    exact .inl fresh.noted

/-- The request number 5: the taker buys 50 of market 7 at the mark 990000, band 500 bps. -/
def tradeIx : ByteArray :=
  ⟨⟨[2, 1, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes 5 ++ [1, 0, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes 7 ++ u64ToLeBytes 50 ++
    u64ToLeBytes 990000 ++ u64ToLeBytes 500 ++ u64ToLeBytes 0⟩⟩

def quoteCall (c : Chain) (context : (c.acctOrEmpty contextKey).data.size = 776)
    (owner : c.acctOrEmpty ownerKey = ownerAcct) (adapter : c.acctOrEmpty adapterKey = adapterAcct) : Audit.Quote where
  c := later c 20 1004
  pid := progKey
  sg := []
  ix := tradeIx
  metas := [⟨contextKey, true⟩, ⟨ownerKey, false⟩, ⟨adapterKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 3
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 3 ≤ _ by decide) (by decide) fun m member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · change (c.acctOrEmpty contextKey).data.size ≤ _
      rw [context]
      decide
    · change (c.acctOrEmpty ownerKey).data.size ≤ _
      rw [owner]
      decide
    · change (c.acctOrEmpty adapterKey).data.size ≤ _
      rw [adapter]
      decide +kernel
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

/-- What the note left. -/
structure Priced (a : ChainAcct) : Prop where
  context : IsContext a progKey
  halfSpread : (view a.data).halfSpreadBps = 2
  impact : (view a.data).impactBps = 0
  maxFill : (view a.data).maxFillQty = 100
  paused : (view a.data).paused = 0
  count : (view a.data).allowedCount = 1
  market : marketOf a.data 0 = 7
  maxAge : (view a.data).maxAge = 60
  rate : (view a.data).staleCentiBps = 50
  price : notedPrice a.data 0 = 1000000
  time : notedTime a.data 0 = 1000
  clock : notedClock a.data 0 = 1

theorem trade_works (c : Chain) (priced : Priced (c.acctOrEmpty contextKey))
    (size : (c.acctOrEmpty contextKey).data.size = 776) (owner : c.acctOrEmpty ownerKey = ownerAcct)
    (adapter : c.acctOrEmpty adapterKey = adapterAcct) :
    let q := quoteCall c size owner adapter
    q.ok ∧ q.count = 1 ∧ (q.ask 0).takerBuys ≠ 0 ∧ (q.ask 0).mark < 1000000 ∧
      Noted q.context.old.data q.now (q.ask 0).marketId 1000000 4 ∧
      (quotePrice q.context.new.data 0).toNat = (1000000 : UInt64).toNat + (q.ask 0).mark.toNat * 4 / 10000 := by
  intro q
  have made : quoteCall c size owner adapter = q := rfl
  clear_value q
  have old : q.context.old = c.acctOrEmpty contextKey := made ▸ rfl
  have settings : q.settings = view (c.acctOrEmpty contextKey).data := congrArg (fun a : ChainAcct => view a.data) old
  have one : q.count = 1 := by rw [← made]; rfl
  have buys1 : (q.ask 0).takerBuys = 1 := by
    rw [← made]
    show (MatcherRequest.row tradeIx 0).takerBuys = 1
    decide +kernel
  have buys : (q.ask 0).takerBuys ≠ 0 := buys1 ▸ by decide
  have old0 : (q.ask 0).oldPrice = 0 := by
    rw [← made]
    show (MatcherRequest.row tradeIx 0).oldPrice = 0
    decide +kernel
  have mark : (q.ask 0).mark = 990000 := by
    rw [← made]
    show (MatcherRequest.row tradeIx 0).mark = 990000
    decide +kernel
  have id : (q.ask 0).marketId = 7 := by
    rw [← made]
    show (MatcherRequest.row tradeIx 0).marketId = 7
    decide +kernel
  have band : (q.ask 0).bandBps = 500 := by
    rw [← made]
    show (MatcherRequest.row tradeIx 0).bandBps = 500
    decide +kernel
  have size_ : (q.ask 0).qty = 50 := by
    rw [← made]
    show (MatcherRequest.row tradeIx 0).qty = 50
    decide +kernel
  have now : q.now = ⟨20, 1004⟩ := by rw [← made]; rfl
  have noted : Noted q.context.old.data q.now (q.ask 0).marketId 1000000 4 := by
    rw [old, now, id]
    have placed : place (c.acctOrEmpty contextKey).data 7 = some 0 := by
      unfold place
      rw [priced.count]
      change [0].find? (fun i => marketOf (c.acctOrEmpty contextKey).data i == 7) = some 0
      simp [priced.market]
    refine ⟨0, placed, priced.price, by decide, ?_, ?_⟩
    · rw [priced.time, priced.maxAge, priced.clock]
      unfold Percolator.Oracles.Audit.AdapterRead.Young
      decide
    · rw [priced.clock, priced.time]
      decide
  have priceIs : q.price (q.ask 0) 1000000 4 = 1000396 := by
    have filled : q.filled (q.ask 0) = 50 := by
      unfold Audit.Quote.filled
      rw [size_, settings, priced.maxFill]
      decide
    have values : ∀ side : UInt8 → Bool, q.value side = if side 1 then 49500000 else 0 := by
      intro side
      unfold Audit.Quote.value
      rw [one]
      change (List.map _ [0]).sum = _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, filled, buys1, mark]
      rfl
    have halfIs : q.half (q.ask 0) = 2 := by
      unfold Audit.Quote.half
      dsimp only
      rw [values, values, buys1, settings, priced.halfSpread]
      decide
    have impactIs : q.impact (q.ask 0) = 0 := by
      unfold Audit.Quote.impact
      rw [filled, settings, priced.impact]
      decide
    unfold Audit.Quote.price Audit.Quote.distance
    rw [halfIs, impactIs, settings, priced.rate, buys1, mark]
    decide
  have answerable : q.Answerable (q.ask 0) := by
    unfold Audit.Quote.Answerable
    rw [old0, buys1, size_]
    refine ⟨rfl, by decide, by decide, mark ▸ by decide, mark ▸ by decide, band ▸ by decide, 1000000, 4, noted, ?_⟩
    unfold Audit.Quote.Fits
    rw [priceIs, mark, band]
    decide
  have allowed : q.Allowed := by
    unfold Audit.Quote.Allowed Attempt.Distinct NeverOverflows
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j small => ?_⟩
    · rw [← made]; rfl
    · rw [← made]
      exact show [contextKey, ownerKey, adapterKey].Nodup by decide +kernel
    · rw [← made]; show 64 ≤ 64; exact Nat.le_refl _
    · rw [← made]; rfl
    · rw [old, show q.pid = progKey from made ▸ rfl]
      exact priced.context
    · rw [settings]; exact priced.paused
    · omega
    · omega
    · rw [one, ← made]; show 16 + 1 * 48 ≤ 64; exact Nat.le_refl _
    · rw [settings, priced.maxFill]; decide
    · rw [settings, priced.count]; decide
    · rw [settings, priced.halfSpread]; decide
    · rw [settings, priced.halfSpread, priced.impact, priced.maxFill, priced.maxAge, priced.rate]
      decide +kernel
    · obtain rfl : j = 0 := by omega
      exact answerable
  have ok : q.ok := quote_works q allowed
  refine ⟨ok, one, buys, mark ▸ by decide, noted, ?_⟩
  obtain ⟨⟨-, -, -, quotes, -⟩, -⟩ := quoteEffect q ok
  obtain ⟨⟨real, age, found, value⟩, -⟩ := quotes 0 (by omega)
  have same := noted_unique noted found
  obtain ⟨rfl, rfl⟩ := same
  rw [value, priceIs, mark]
  decide

/-- What the note leaves behind, and the two other accounts. -/
theorem note_leaves (c : Chain) (fresh : Fresh (c.acctOrEmpty contextKey))
    (adapter : c.acctOrEmpty adapterKey = adapterAcct) :
    let n := noteCall c fresh.size adapter
    Priced (n.committed.acctOrEmpty contextKey) ∧ (n.committed.acctOrEmpty contextKey).data.size = 776 ∧
      n.committed.acctOrEmpty ownerKey = c.acctOrEmpty ownerKey ∧
      n.committed.acctOrEmpty adapterKey = adapterAcct := by
  intro n
  obtain ⟨ok, price, time, pyth⟩ := note_call_works c fresh adapter
  change n.ok at ok
  change n.price = 1000000 at price
  change n.time = 1000 at time
  change n.pyth = true at pyth
  have made : noteCall c fresh.size adapter = n := rfl
  clear_value n
  have old : n.context.old = c.acctOrEmpty contextKey := made ▸ rfl
  have index : n.index = 0 := by rw [← made]; rfl
  have key : n.context.key = contextKey := made ▸ rfl
  obtain ⟨effect, data, only, -⟩ := noteEffect n ok
  have other : ∀ k ∈ [ownerKey, adapterKey], n.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k member
    have away : ∀ x ∈ [ownerKey, adapterKey], x ∉ [contextKey] := by decide +kernel
    have before : n.c.acctOrEmpty k = c.acctOrEmpty k := by rw [← made]; rfl
    exact (only k (key ▸ away k member)).trans before
  obtain ⟨newPrice, newTime, newClock, marker, state, -, arrays⟩ := effect
  obtain ⟨live, same, size⟩ := data
  have lives : (n.context.new).lamports ≠ 0 := by
    rw [same, old]
    exact fresh.context.1
  have after : n.context.new = n.committed.acctOrEmpty contextKey := by
    rw [← key]
    exact n.after_survivor ok lives
  rw [after] at newPrice newTime newClock marker state arrays same size
  rw [old] at same size state arrays
  rw [index] at newPrice newTime newClock
  have long : (n.committed.acctOrEmpty contextKey).data.size = 776 := size.trans fresh.size
  refine ⟨⟨⟨?_, ?_, long, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, newPrice.trans price, newTime.trans time, ?_⟩, long,
    other _ (.head _), (other _ (.tail _ (.head _))).trans adapter⟩
  · rw [same]
    exact fresh.context.1
  · rw [same]
    exact fresh.context.2.1
  · exact marker.trans (old ▸ fresh.context.2.2.2)
  · rw [state]; exact fresh.halfSpread
  · rw [state]; exact fresh.impact
  · rw [state]; exact fresh.maxFill
  · rw [state]; exact fresh.paused
  · rw [state]; exact fresh.count
  · exact (congrArg Context.market0 state).trans fresh.market
  · rw [state]; exact fresh.maxAge
  · rw [state]; exact fresh.rate
  · rw [newClock, pyth]
    rfl

/-- A note and, some slots later, a trade, from any chain with a fresh context. -/
theorem note_then_trade (c : Chain) (fresh : Fresh (c.acctOrEmpty contextKey))
    (owner : c.acctOrEmpty ownerKey = ownerAcct) (adapter : c.acctOrEmpty adapterKey = adapterAcct) :
    ∃ (n : Audit.Note) (q : Audit.Quote), n.ok ∧ q.ok ∧ n.pyth = true ∧ n.c.accts = c.accts ∧ n.pid = progKey ∧
      n.context.key = contextKey ∧ q.c.accts = n.committed.accts ∧ n.c.slot < q.c.slot ∧ q.pid = n.pid ∧
      q.context.key = n.context.key ∧ q.count = 1 ∧ (q.ask 0).takerBuys ≠ 0 ∧ (q.ask 0).mark < 1000000 ∧
      Noted q.context.old.data q.now (q.ask 0).marketId 1000000 4 ∧
      (quotePrice q.context.new.data 0).toNat = (1000000 : UInt64).toNat + (q.ask 0).mark.toNat * 4 / 10000 := by
  obtain ⟨noted, -, -, pyth⟩ := note_call_works c fresh adapter
  obtain ⟨priced, size, owner', adapter'⟩ := note_leaves c fresh adapter
  obtain ⟨traded, one, buys, mark, at_, price⟩ := trade_works _ priced size (owner'.trans owner) adapter'
  exact ⟨_, _, noted, traded, pyth, rfl, rfl, rfl, rfl, show (11 : UInt64) < 20 by decide, rfl, rfl, one, buys, mark,
    at_, price⟩

/-- A trade after a note: the request's mark is 990000, the noted price 1000000 is 4 s old. -/
theorem someTradeAfterANote : Audit.SomeTradeAfterANote := by
  obtain ⟨fresh, owner, adapter⟩ := set_up_left
  obtain ⟨n, q, noted, traded, pyth, accts, pid, key, then_, later_, samePid, sameKey, one, buys, mark, at_, price⟩ :=
    note_then_trade setup.committed fresh owner adapter
  have ours : setup.pid = progKey := rfl
  have context : setup.context.key = contextKey := rfl
  exact ⟨setup, n, q, 1000000, set_up, noted, traded, asked.halfSpread, asked.impact, asked.rate, pyth, accts,
    pid.trans ours.symm, key.trans context.symm, then_, later_, samePid, sameKey, one, buys, mark, at_, price⟩

/-- The premises of `OwnerStays`, for a context that `InitPropAmm` made from a blank account, over a history in which
    its settings change. -/
theorem ownerStaysPremises : ∃ (dep : Deployment) (c0 c c' : Chain) (made : TxEntry) (history : List TxEntry)
    (k : Pubkey), dep.entrypoint = entry ∧ byteArrayReadU32 (c0.acctOrEmpty k).data 0 = 0 ∧
      EntryStep dep c0 made c ∧ HistoryPath (EntryStep dep) c history c' ∧ IsContext (c.acctOrEmpty k) dep.progId ∧
      (view (c'.acctOrEmpty k).data).halfSpreadBps ≠ (view (c.acctOrEmpty k).data).halfSpreadBps := by
  have now : (view (second.committed.acctOrEmpty contextKey).data).halfSpreadBps = 20 := by
    obtain ⟨effect, data, -⟩ := Proofs.effect second second_ok
    have lives : (second.context.new).lamports ≠ 0 := by
      rw [data.2.1]
      exact set_up_left.1.context.1
    have after : second.context.new = second.committed.acctOrEmpty contextKey := second.after_survivor second_ok lives
    have state := effect.2.1
    rw [after] at state
    rw [state]
    change byteArrayReadU64 secondIx 4 = 20
    decide +kernel
  refine ⟨dep, setup.c, setup.committed, second.committed, _, _, contextKey, rfl, by decide +kernel,
    stepped setup rfl set_up, .entry (stepped second rfl second_ok) (.nil _), set_up_left.1.context, ?_⟩
  rw [now, set_up_left.1.halfSpread]
  decide

end Percolator.PropAmm.Proofs.Example

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs.Example."
