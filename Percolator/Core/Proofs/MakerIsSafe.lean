import Percolator.Matchers.Audit.PropAmmWithCore
import Percolator.Matchers.Proofs.CalleeRan
import Percolator.Core.Proofs.TradeWithMatcherPage
import Percolator.Core.Proofs.TradeWithMatcherAsked
import Percolator.Matchers.Proofs.PropAmmForCore

/-! # The sentences of `Matchers/Audit/PropAmmWithCore`

From a fill of an Op 23 to the PropAMM's quote for it (`quoted`), then arithmetic. Issue #446. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.MakerIsSafe
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.PropAmm.Audit.WithCore

/-! ## Goals 2 and 3: from the trade to the PropAMM's quote -/

section Bridge
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.PropAmm (Audit.Quote)

/-- **What Core did (hard).** The matcher was called once with the request, on the chain before, and what stands in the
matcher's account after the transaction is what it left there (`TradeWithMatcherDone.done_call`; Core writes nothing
into that account). The data is the request (`TradeWithMatcherAsked.data_is`). -/
theorem core_call (t : Call) (ok : t.ok) (sane : Sane t.c t.pid t.dex.key) :
    ∃ c₂, AfterCall t.cpi t.matcher.key (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).bytes
        (TradeOp23.given t.ctx.key t.maker.key t.instructions.key) t.c c₂ ∧
      (c₂.acctOrEmpty t.ctx.key).data = t.ctx.new.data := by
  obtain ⟨count, b, c₂, before, after, new, -⟩ := Percolator.Core.Proofs.TradeWithMatcherDone.done_call t ok sane
  rw [Percolator.Core.Proofs.TradeWithMatcherAsked.data_is t sane count before] at after
  exact ⟨c₂, after, new.symm⟩

/-- **That instruction is a `PropAmm.Audit.Quote`.** Build it from the parts of `CalleeRan`: `ix` is
`⟨r.bytes.toArray⟩`, its first byte is 2, there are three accounts (`metasOf`), `cpi`, `linked`, `returns` are those of
`CalleeRan`. `ok` is its last but one part, `committed` its last. -/
theorem quote_attempt {program ctx maker instructions : Pubkey} {r : MatcherRequest} {c₀ after : Chain}
    (ran : CalleeRan program PropAmm.entry r.bytes (TradeOp23.given ctx maker instructions) c₀ after) :
    ∃ d : PropAmm.Audit.Quote, d.ok ∧ d.c = c₀ ∧ d.pid = program ∧ d.ix = ⟨r.bytes.toArray⟩ ∧
      d.context.key = ctx ∧ d.committed = after := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, sent, -, bounds, run, accepted, done⟩ := ran
  have bytes : ix = ⟨r.bytes.toArray⟩ := ByteArray.ext (Array.toList_inj.mp sent)
  have opcode : 0 < ix.size ∧ byteArrayRead ix 0 = 2 := by
    subst bytes
    exact ⟨Nat.succ_pos _, rfl⟩
  let d : PropAmm.Audit.Quote :=
    ⟨c₀, program, signers, ix, metasOf (TradeOp23.given ctx maker instructions), inner, linked, returns,
      Nat.le_refl _, bounds, opcode, policy, unlinked⟩
  have ran : PropAmm.entry ACC_MEM_LO d.start = .ok () post := run
  refine ⟨d, ⟨post, ran, accepted⟩, rfl, rfl, bytes, rfl, ?_⟩
  unfold Attempt.committed
  rw [d.result_of_run ran accepted]
  exact done.symm

/-- A quote changes only the data of its context, not the length. -/
theorem quote_context (d : PropAmm.Audit.Quote) (ok : d.ok) :
    d.committed.acctOrEmpty d.context.key = d.context.new ∧ d.context.new.data.size = d.context.old.data.size := by
  obtain ⟨-, ⟨live, same, size⟩, -⟩ := (PropAmm.Proofs.quote_both d ok).2
  refine ⟨?_, size⟩
  have stays : d.context.new.lamports ≠ 0 := by
    rw [same]
    exact live
  change (d.after.acctOrEmpty d.context.key).lamports ≠ 0 at stays
  change _ = d.after.acctOrEmpty d.context.key
  rw [d.after_eq ok] at stays ⊢
  revert stays
  unfold Chain.acctOrEmpty removeEmptied
  dsimp only
  cases d.committed.accts d.context.key with
  | none => exact fun _ => rfl
  | some a =>
    dsimp only
    intro stays
    split at stays <;> rename_i found
    · split at found
      · cases found
      · cases found
        rfl
    · exact absurd rfl stays

/-- **What the quote says of row `j` of Core's request.** `PropAmm.Proofs.quoteExactlyWhenAllowed` gives `d.Allowed`
(its `Answerable` has `oldPrice = 0`), `quoteEffect` gives `d.Effect`. `d.count` and `d.ask j` are read back with
`MatcherRequest.count_bytes` and `MatcherRequest.row_bytes`, as in `PropAmm.Proofs.takes_request`. -/
theorem quote_says (d : PropAmm.Audit.Quote) (ok : d.ok) (r : MatcherRequest) (sent : d.ix = ⟨r.bytes.toArray⟩)
    (few : r.asks.length ≤ 8) (j : Nat) (h : j < r.asks.length) :
    r.asks[j].oldPrice = false ∧
      (∃ real age, PropAmm.Audit.Noted d.context.old.data d.now r.asks[j].asRow.marketId real age ∧
        (PropAmm.Audit.quotePrice d.context.new.data j).toNat = d.price r.asks[j].asRow real age) ∧
      0 < (PropAmm.Audit.quotePrice d.context.new.data j).toNat ∧
      PropAmm.Audit.quoteQty d.context.new.data j = d.filled r.asks[j].asRow := by
  have count : d.count = r.asks.length := by
    unfold PropAmm.Audit.Quote.count
    rw [sent, r.count_bytes, UInt8.toNat_ofNat_of_lt' (show r.asks.length < UInt8.size by
      change _ < 256
      omega)]
  have ask : d.ask j = r.asks[j].asRow := by
    unfold PropAmm.Audit.Quote.ask
    rw [sent, r.row_bytes j h]
  have small : j < d.count := count ▸ h
  have allowed := (PropAmm.Proofs.quoteExactlyWhenAllowed.2 d).mp ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, each⟩ := allowed
  have young := (each j small).1
  obtain ⟨⟨-, -, -, quotes, -⟩, -⟩ := PropAmm.Proofs.quoteEffect d ok
  obtain ⟨price, qty⟩ := quotes j small
  have good := PropAmm.Proofs.quoteGood d ok j small
  dsimp only at good
  obtain ⟨-, -, -, -, -, ⟨positive, -⟩, -⟩ := good
  rw [ask] at young price qty
  refine ⟨?_, price, positive, qty⟩
  cases old : r.asks[j].oldPrice
  · rfl
  · simp [MatcherAsk.asRow, old] at young

/-- The discount for two sides takes at most half of the half-spread. -/
theorem half_floor (d : PropAmm.Audit.Quote) (a : MatcherRow) :
    d.settings.halfSpreadBps.toNat - d.settings.halfSpreadBps.toNat / 2 ≤ d.half a := by
  dsimp only [PropAmm.Audit.Quote.half]
  split
  · omega
  · split
    · omega
    · have : d.settings.halfSpreadBps.toNat / 2 * d.value (fun s => !(s == a.takerBuys)) /
          d.value (· == a.takerBuys) ≤ d.settings.halfSpreadBps.toNat / 2 :=
        Nat.div_le_of_le_mul (by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (by omega))
      omega

/-- At the mark or better for `p`, the price difference of a fill is in `p`'s favour. -/
private theorem paid (f : Fill) (c : Chain) (p : Pubkey)
    (side : if p = f.buyer then f.price ≤ f.mark c else f.mark c ≤ f.price) :
    (if p = f.buyer then f.priceDiff c else -f.priceDiff c) =
      if f.price = 0 then 0 else -(divUp (f.qty * f.far c) POS_SCALE.toNat : Int) := by
  have none : f.mark c = f.price → divUp (f.qty * f.far c) POS_SCALE.toNat = 0 := fun same => by
    simp [Fill.far, same, divUp]
  unfold Fill.priceDiff
  dsimp only
  by_cases zero : f.price = 0
  · simp [zero]
  · simp only [ite_eq_right zero]
    split at side <;> rename_i buys
    · simp only [ite_eq_left buys]
      split
      · rw [none (by omega)]
        rfl
      · rfl
    · simp only [ite_eq_right buys, ite_eq_left side]

/-- A maker who sells at the mark or above, or buys at the mark or below, pays at most the fee. -/
theorem cost_le_fee (f : Fill) (c : Chain) (p : Pubkey)
    (side : if p = f.buyer then f.price ≤ f.mark c else f.mark c ≤ f.price) : f.cost c p ≤ f.fee c p := by
  unfold Fill.cost
  rw [paid f c p side]
  split <;> omega

/-- Nobody opens or takes over more than the quantity. -/
theorem adds_le_qty (f : Fill) (c : Chain) (p : Pubkey) : f.adds c p ≤ f.qty := by
  have : f.bothClose c ≤ f.qty := Nat.min_le_left _ _
  have : f.handedOver c ≤ f.qty - f.bothClose c := Nat.min_le_left _ _
  unfold Fill.adds Fill.bothOpen
  split <;> omega

private theorem divUp_bounds (a : Nat) {b : Nat} (positive : 0 < b) : a ≤ divUp a b * b ∧ divUp a b * b < a + b := by
  unfold divUp
  split
  · have : a = 0 := by omega
    omega
  · have := Nat.div_add_mod (a + b - 1) b
    have := Nat.mod_lt (a + b - 1) positive
    rw [Nat.mul_comm]
    omega

/-- A fee on `A ≤ Q` contracts, rounded up twice, against the price difference on `Q`, rounded up once. -/
private theorem fee_le_diff {A Q M B F : Nat} (fewer : A ≤ Q) (bps : B ≤ 10000) (wide : M * B / 10000 ≤ F) :
    divUp (divUp (A * M) 1000000 * B) 10000 ≤ divUp (Q * F) 1000000 + (2 * Q / 1000000 + 3) := by
  have outer := (divUp_bounds (divUp (A * M) 1000000 * B) (b := 10000) (by omega)).2
  have inner := (divUp_bounds (A * M) (b := 1000000) (by omega)).2
  have diff := (divUp_bounds (Q * F) (b := 1000000) (by omega)).1
  generalize divUp (divUp (A * M) 1000000 * B) 10000 = y at *
  generalize divUp (A * M) 1000000 = x at *
  generalize divUp (Q * F) 1000000 = z at *
  have first : x * B * 1000000 ≤ (A * M + 999999) * B := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right B (by omega)
  have second : A * M * B ≤ Q * (10000 * F + 9999) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul fewer (by omega)
  have small : 999999 * B ≤ 999999 * 10000 := Nat.mul_le_mul_left _ bps
  rw [Nat.add_mul] at first
  rw [Nat.mul_add, Nat.mul_left_comm] at second
  omega

/-- With a price at least the fee away from the mark, on the maker's side, the fee is paid but for rounding. -/
theorem cost_le_rounding (f : Fill) (c : Chain) (p : Pubkey) (adds : f.adds c p ≤ f.qty) (priced : f.price ≠ 0)
    (side : if p = f.buyer then f.price ≤ f.mark c else f.mark c ≤ f.price)
    (bps : (f.m c).tradeFeeBps.toNat ≤ 10000)
    (far : f.mark c * (f.m c).tradeFeeBps.toNat / 10000 ≤ f.far c) :
    f.cost c p ≤ (2 * f.qty / POS_SCALE.toNat + 3 : Nat) := by
  have fee : f.fee c p ≤ divUp (f.qty * f.far c) POS_SCALE.toNat + (2 * f.qty / POS_SCALE.toNat + 3) :=
    fee_le_diff adds bps far
  unfold Fill.cost
  rw [paid f c p side, ite_eq_right priced]
  omega

/-- What one fill of a trade through the PropAMM is. `real` is the noted price of the fill's market, `age` its age at
the time of the trade. -/
structure Quoted (t : Call) (f : Fill) : Prop where
  sides : (f.seller = t.maker.key ∧ f.buyer ≠ t.maker.key) ∨ (f.buyer = t.maker.key ∧ f.seller ≠ t.maker.key)
  active : (f.m t.c).status = STATUS_ACTIVE
  young : Young t.c (f.m t.c)
  limit : f.qty ≤ (PropAmm.Audit.view t.ctx.old.data).maxFillQty.toNat
  spread : (PropAmm.Audit.view t.ctx.old.data).halfSpreadBps.toNat ≤ 10000
  price : ∃ (real : UInt64) (age dist : Nat),
    PropAmm.Audit.Noted t.ctx.old.data ⟨t.c.slot, t.c.unixTimestamp⟩ (f.m t.c).marketId real age ∧
    dist ≤ PropAmm.Audit.widestDistance (PropAmm.Audit.view t.ctx.old.data) (f.mark t.c) ∧
    f.mark t.c * ((PropAmm.Audit.view t.ctx.old.data).halfSpreadBps.toNat -
        (PropAmm.Audit.view t.ctx.old.data).halfSpreadBps.toNat / 2) / 10000 ≤ dist ∧
    f.mark t.c * ((PropAmm.Audit.view t.ctx.old.data).staleCentiBps.toNat * age) / 1000000 ≤ dist ∧
    (f.seller = t.maker.key → f.price = max (f.mark t.c) real.toNat + dist) ∧
    (f.buyer = t.maker.key → f.price ≠ 0 ∧ f.price + dist = min (f.mark t.c) real.toNat)

private theorem data_of {a b : ChainAcct} (same : CpiAccountSnapshot.of a = CpiAccountSnapshot.of b) :
    a.data = b.data := by
  have list := congrArg (·.data) same
  simp only [CpiAccountSnapshot.of] at list
  exact ByteArray.ext (Array.toList_inj.mp list)

private theorem quoted (t : Call) (happened : t.Happened)
    (deployed : Deployed t.matcher.key PropAmm.entry t.cpi t.linked) (f : Fill) (mem : f ∈ t.fills) : Quoted t f := by
  obtain ⟨ok, sane⟩ := happened
  obtain ⟨accounts, few, -⟩ := Percolator.Core.Proofs.TradeWithMatcherPage.onlyIf t ⟨ok, sane⟩
  have two : t.taker.key ≠ t.maker.key := accounts.1
  have owner : (t.c.acctOrEmpty t.ctx.key).owner = t.matcher.key := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, owner, -⟩ := accounts
    exact owner
  obtain ⟨c₂, called, kept⟩ := core_call t ok sane
  obtain ⟨c₀, after, contents, clock, ran, held⟩ := Percolator.Matchers.Proofs.deployed_ran deployed called
  obtain ⟨d, dok, dc, dpid, dix, dkey, dafter⟩ := quote_attempt ran
  have listed : (t.ctx.key, true, false) ∈ TradeOp23.given t.ctx.key t.maker.key t.instructions.key :=
    List.mem_cons_self
  have before : (c₀.acctOrEmpty t.ctx.key).data = t.ctx.old.data := by
    have list := congrArg (·.data) (contents _ listed)
    simp only [CpiAccountSnapshot.of] at list
    exact ByteArray.ext (Array.toList_inj.mp list)
  have old : d.context.old.data = t.ctx.old.data := by
    change (d.c.acctOrEmpty d.context.key).data = _
    rw [dc, dkey, before]
  have allowed := (Percolator.PropAmm.Proofs.quoteExactlyWhenAllowed.2 d).mp dok
  obtain ⟨-, -, -, -, record, -, -, -, -, -, -, half, -⟩ := allowed
  have size : (t.c.acctOrEmpty t.ctx.key).data.size = 776 := by
    have recorded : d.context.old.data.size = 776 := record.2.2.1
    rw [old] at recorded
    exact recorded
  obtain ⟨new, same_size⟩ := quote_context d dok
  replace new := congrArg ChainAcct.data new
  rw [dafter, dkey] at new
  have left : (after.acctOrEmpty t.ctx.key).data.size = (t.c.acctOrEmpty t.ctx.key).data.size := by
    rw [new, same_size, old, size]
    exact size
  have answer : t.ctx.new.data = d.context.new.data := by
    rw [← kept, data_of (held _ false listed owner left (by rw [size]; decide)), new]
  -- the fill is the one of an order
  change f ∈ TradeOp23.fillsAt t.taker.key t.maker.key t.orders t.ctx.new.data at mem
  obtain ⟨⟨o, j⟩, ho, rfl⟩ := List.mem_map.mp mem
  obtain ⟨small, is⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ho)
  have length : (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.length = t.orders.length :=
    List.length_map ..
  have h : j < (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks.length := length ▸ small
  have ask : (TradeOp23.request t.c t.maker.key t.ctx.key t.orders).asks[j] = TradeOp23.row t.c t.maker.key o := by
    simp only [TradeOp23.request, List.getElem_map, is]
  obtain ⟨young, ⟨real, age, noted, price⟩, positive, qty⟩ := quote_says d dok _ dix (length ▸ few) j h
  rw [ask] at young noted price qty
  rw [← answer] at price positive qty
  have live : (marketAt t.c o.market).status = STATUS_ACTIVE ∧ Young t.c (marketAt t.c o.market) :=
    Decidable.not_not.mp (of_decide_eq_false young)
  have settings : d.settings = PropAmm.Audit.view t.ctx.old.data := congrArg PropAmm.Audit.view old
  have floor := half_floor d (TradeOp23.row t.c t.maker.key o).asRow
  rw [settings] at floor
  have spread : (PropAmm.Audit.view t.ctx.old.data).halfSpreadBps.toNat ≤ 10000 := by
    rw [← settings]
    exact UInt64.le_iff_toNat_le.mp half
  rw [old] at noted
  have least : (marketAt t.c o.market).markPrice.toNat *
        ((PropAmm.Audit.view t.ctx.old.data).halfSpreadBps.toNat -
          (PropAmm.Audit.view t.ctx.old.data).halfSpreadBps.toNat / 2) / 10000 ≤
      d.distance (TradeOp23.row t.c t.maker.key o).asRow age := by
    unfold PropAmm.Audit.Quote.distance
    change _ ≤ (marketAt t.c o.market).markPrice.toNat * _ / 1000000
    refine Nat.le_trans (Nat.le_of_eq (Nat.mul_div_mul_right _ _ (show 0 < 100 by decide)).symm) ?_
    refine Nat.div_le_div_right ?_
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    omega
  have aged : (marketAt t.c o.market).markPrice.toNat *
        ((PropAmm.Audit.view t.ctx.old.data).staleCentiBps.toNat * age) / 1000000 ≤
      d.distance (TradeOp23.row t.c t.maker.key o).asRow age := by
    unfold PropAmm.Audit.Quote.distance
    rw [settings]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have most := PropAmm.Proofs.distance_le_widest d (TradeOp23.row t.c t.maker.key o).asRow _ _ _ _ _ noted
    settings.symm
  rw [settings] at most
  have now : d.now = ⟨t.c.slot, t.c.unixTimestamp⟩ := by
    unfold PropAmm.Audit.Quote.now
    rw [dc, show c₀.slot = t.c.slot from congrArg (·.1) clock,
      show c₀.unixTimestamp = t.c.unixTimestamp from congrArg (·.2.1) clock]
  rw [now] at noted
  refine ⟨?_, live.1, live.2, ?_, spread, real, age,
    d.distance (TradeOp23.row t.c t.maker.key o).asRow age, noted, most, least, aged, ?_, ?_⟩
  · dsimp only
    by_cases buys : o.flag2 = true
    · rw [ite_eq_left buys, ite_eq_left buys]
      exact .inl ⟨rfl, two⟩
    · rw [ite_eq_right buys, ite_eq_right buys]
      exact .inr ⟨rfl, two⟩
  · change (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.qty j)).toNat ≤ _
    change byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.qty j) = _ at qty
    rw [qty, ← settings]
    refine UInt64.le_iff_toNat_le.mp ?_
    change min o.qty d.settings.maxFillQty ≤ d.settings.maxFillQty
    rw [UInt64.min_def]
    split
    · assumption
    · exact UInt64.le_refl _
  · intro seller
    have buys : o.flag2 = true := by
      cases flag : o.flag2
      · simp only [flag, Bool.false_eq_true, ite_false] at seller
        exact absurd seller two
      · rfl
    change (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.price j)).toNat = _
    change (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.price j)).toNat = _ at price
    rw [price]
    unfold PropAmm.Audit.Quote.price
    rw [ite_eq_left (show (TradeOp23.row t.c t.maker.key o).asRow.takerBuys ≠ 0 by
      simp [MatcherAsk.asRow, TradeOp23.row, buys])]
    rfl
  · intro buyer
    have sells : o.flag2 = false := by
      cases flag : o.flag2
      · rfl
      · simp only [flag, ite_true] at buyer
        exact absurd buyer two
    change (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.price j)).toNat = _ at price
    have sold : ¬ (TradeOp23.row t.c t.maker.key o).asRow.takerBuys ≠ 0 := by
      simp [MatcherAsk.asRow, TradeOp23.row, sells]
    change 0 < (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.price j)).toNat at positive
    unfold PropAmm.Audit.Quote.price at price
    rw [ite_eq_right sold] at price
    change _ = min (marketAt t.c o.market).markPrice.toNat real.toNat - _ at price
    refine ⟨show (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.price j)).toNat ≠ 0 by omega, ?_⟩
    exact show (byteArrayReadU64 t.ctx.new.data (MatcherAnswerAt.price j)).toNat +
      d.distance (TradeOp23.row t.c t.maker.key o).asRow age =
        min (marketAt t.c o.market).markPrice.toNat real.toNat by omega

private theorem mark_pos {c : Chain} {m : Rec.Market} (young : Young c m) : 0 < m.markPrice.toNat :=
  Nat.pos_of_ne_zero fun zero => young.1 (UInt64.toNat_inj.mp zero)

/-- The maker's side of the price: not worse than the mark. -/
private theorem side {t : Call} {f : Fill} (q : Quoted t f) :
    (if t.maker.key = f.buyer then f.price ≤ f.mark t.c else f.mark t.c ≤ f.price) ∧
      (if f.seller = t.maker.key then f.mark t.c ≤ f.price else f.price ≤ f.mark t.c) ∧ f.price ≠ 0 := by
  obtain ⟨real, -, dist, -, -, -, -, sells, buys⟩ := q.price
  have positive : 0 < f.mark t.c := mark_pos q.young
  rcases q.sides with ⟨seller, buyer⟩ | ⟨buyer, seller⟩
  · have price := sells seller
    rw [ite_eq_right (Ne.symm buyer), ite_eq_left seller]
    omega
  · have price := buys buyer
    rw [ite_eq_left buyer.symm, ite_eq_right seller]
    omega

end Bridge

theorem makerPaysAtMostTheFee : MakerPaysAtMostTheFee := by
  intro t happened deployed f mem
  have q := quoted t happened deployed f mem
  obtain ⟨paid, price, -⟩ := side q
  exact ⟨price, q.active, q.young, q.limit, cost_le_fee f t.c t.maker.key paid⟩

theorem neverWorseThanTheRealPrice : NeverWorseThanTheRealPrice := by
  intro t happened deployed f mem
  have q := quoted t happened deployed f mem
  obtain ⟨real, age, dist, noted, -, -, aged, sells, buys⟩ := q.price
  refine ⟨real, age, noted, ?_⟩
  dsimp only
  rcases q.sides with ⟨seller, -⟩ | ⟨buyer, seller⟩
  · rw [ite_eq_left seller]
    have price := sells seller
    omega
  · rw [ite_eq_right seller]
    have price := buys buyer
    omega

theorem takerPaysAtMostTheWidestDistance : TakerPaysAtMostTheWidestDistance := by
  intro t happened deployed f mem
  have q := quoted t happened deployed f mem
  obtain ⟨real, age, dist, noted, most, -, -, sells, buys⟩ := q.price
  obtain ⟨i, at_, price, live, -, -⟩ := noted
  refine ⟨i, at_, price ▸ live, ?_⟩
  dsimp only
  rw [price]
  rcases q.sides with ⟨seller, -⟩ | ⟨buyer, seller⟩
  · rw [ite_eq_left seller]
    have := sells seller
    omega
  · rw [ite_eq_right seller]
    have := buys buyer
    omega

theorem spreadCoversTheFee : SpreadCoversTheFee := by
  intro t happened deployed f mem wide
  have q := quoted t happened deployed f mem
  obtain ⟨paid, -, priced⟩ := side q
  have spread := q.spread
  refine cost_le_rounding f t.c t.maker.key (adds_le_qty _ _ _) priced paid (by omega) ?_
  obtain ⟨real, -, dist, -, -, far, -, sells, buys⟩ := q.price
  have least : f.mark t.c * (f.m t.c).tradeFeeBps.toNat / 10000 ≤ dist :=
    Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) far
  unfold TradeText.Fill.far
  rcases q.sides with ⟨seller, -⟩ | ⟨buyer, -⟩
  · have price := sells seller
    omega
  · have price := buys buyer
    omega

end Percolator.Core.Proofs.MakerIsSafe
