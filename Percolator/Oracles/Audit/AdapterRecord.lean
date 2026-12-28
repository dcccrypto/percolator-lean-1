import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseSyntax
import Percolator.OracleAdapter

/-!
# Oracle adapter Op 2 `Record`

An adapter remembers what its feeds say. It has one feed, or a base and a quote feed, both chosen at Init. A Record
looks at one of them and notes what it finds. Anybody can record, at any time and in any order. That is harmless:
* An older publication changes no price (4), so nobody can bring back a price that a newer one replaced.
* A price is `live` only as long as it is the newest publication that was ever seen (7).
* The crank takes a price only if it is live and was looked at in the same slot (`AdapterCrank`).

What the bytes of each kind of feed account mean is on the page `AdapterRead`. Pyth and Chainlink count age in Unix
seconds; Custom and Switchboard count in slots (WARNING on `AdapterRead`: after a halt of the chain, a slot-timed feed
is one slot old).

ACCEPTED RISK: whoever records chooses which publications the average sees. Skipping some makes the average lag behind
the feed. It can never take a price that the feed did not publish.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterRecord
open LeanSVM LeanSVM.Verify Percolator Percolator.Oracle Percolator.OracleAdapter

accounts RecordAccounts := adapter, feed

svm_call Record accounts RecordAccounts entry Percolator.Oracle.Adapter.dispatch opcode 2 records adapter : Rec.Adapter

/-- One side of an adapter, base or quote, as its record holds it. -/
def side (a : Rec.Adapter) (quote : Bool) : Side :=
  if quote then ⟨a.quoteSeen, a.quoteLive != 0, a.quoteId, a.quotePrice, a.quoteConf, a.quoteTime, a.quoteLookedAt⟩
  else ⟨a.baseSeen, a.baseLive != 0, a.baseId, a.basePrice, a.baseConf, a.baseTime, a.baseLookedAt⟩

/-- The adapter with this side replaced by `s`. -/
def withSide (a : Rec.Adapter) (quote : Bool) (s : Side) : Rec.Adapter :=
  let live := if s.live then 1 else 0
  if quote then { a with
    quoteSeen := s.seen, quoteLive := live, quoteId := s.id, quotePrice := s.price, quoteConf := s.conf
    quoteTime := s.time, quoteLookedAt := s.lookedAt }
  else { a with
    baseSeen := s.seen, baseLive := live, baseId := s.id, basePrice := s.price, baseConf := s.conf
    baseTime := s.time, baseLookedAt := s.lookedAt }

/-- The format of a side's feed, its account and the owner of that account, as Init fixed them. -/
def feedOf (a : Rec.Adapter) (quote : Bool) : UInt8 × Pubkey × Pubkey :=
  if quote then (a.quoteFeedType, a.quoteFeed, a.quoteFeedOwner) else (a.feedType, a.feedAccount, a.feedOwner)

/-- How a feed account is read, by its format: 0 custom, 1 Pyth, 2 Chainlink, 3 Switchboard. -/
def reader (quote : Bool) (format : UInt8) (limits : Limits) : Query (Fin 2) 2 Reading :=
  if format = 0 then judged false (seeCustom 1) limits
  else if format = 1 then pythReading limits quote
  else if format = 2 then judged true (seeChainlink 1) limits
  else judged false (seeSwitchboard 1) limits

namespace Record
variable (d : Record)

/-- The second byte of the data: the format, and 4 more for the quote side. -/
def kind : UInt8 := byteArrayRead d.ix 1
def quote : Bool := decide (4 ≤ d.kind)
def format : UInt8 := if d.quote then d.kind - 4 else d.kind

/-- The feed account says `r` now. The adapter's limits decide whether that price can be used. -/
def Reads (r : Reading) : Prop :=
  let a := d.adapter.before
  (reader d.quote d.format ⟨⟨d.c.slot, d.c.unixTimestamp⟩, a.maxFeedAge, a.maxConfBps⟩).eval d.inputs = .ok r

/-- When a record is allowed: a writable adapter of this program, and the feed account that Init fixed for this side,
    with the same owner and format, long enough to be read. An adapter without a quote feed has no quote side. Nobody
    has to sign. Nothing is asked about the price: a stale, wide, broken or old publication is accepted too, and 4 says
    what is then noted. More accounts may follow. -/
def Allowed : Prop :=
  2 ≤ d.ix.size ∧ d.kind < 8 ∧ d.adapter.key ≠ d.feed.key ∧ d.adapter.writable ∧
  IsRecord d.adapter.old d.pid Rec.Adapter.size Rec.Adapter.marker ∧
  (d.quote = true → d.adapter.before.flags &&& FLAG_HAS_QUOTE ≠ 0) ∧
  feedOf d.adapter.before d.quote = (d.format, d.feed.key, d.feed.old.owner) ∧ ∃ r, d.Reads r
end Record

/-- 1. A record succeeds exactly when it is allowed. So nobody can stop you from recording. -/
def WhoCan : Prop := Record.AtLeastThisManyAccounts ∧ ∀ d : Record, d.ok ↔ d.Allowed

/-- 2. The side notes what its feed says now, as 4 describes. The base side also moves the average, as 5 and 6 say.
    Nothing else in the adapter changes. -/
def NotesTheFeed : Prop := ∀ d : Record, d.ok → ∃ r, d.Reads r ∧
  let old := d.adapter.before
  let s := side old d.quote
  let now := d.c.slot
  let before : Average := ⟨old.average, old.movedAt⟩
  let after := if d.quote then before else average s r before old.ewmaAlphaBps old.ewmaMaxDevBps now
  d.adapter.after =
    { withSide old d.quote (record s r now) with average := after.value, movedAt := after.movedAt }

/-- 3. Nothing else changes: no money moves, no program is called, and of the adapter only the data changes. It is still
    an adapter. -/
def NothingElse : Prop := ∀ d : Record, d.ok →
  d.OnlyChanges [d.adapter.key] ∧ d.adapter.OnlyDataChanges ∧
  IsRecord d.adapter.new d.pid Rec.Adapter.size Rec.Adapter.marker ∧ d.calls = []

/-- 4. What a side notes. A feed that cannot be read (`ok` is false) makes the side not live. A publication older than
    the newest one seen changes nothing. The newest one is stored and live if it can be used. If it cannot, the side is
    not live, and the last price that could be used stays stored. Every look notes its slot. -/
def WhatIsNoted : Prop := ∀ (s : Side) (r : Reading) (now : UInt64), record s r now =
  if r.ok = false then { s with live := false, lookedAt := now }
  else if r.id < s.seen then { s with lookedAt := now }
  else if r.usable = true then
    { seen := r.id, live := true, id := r.id, price := r.price, conf := r.conf, time := r.time, lookedAt := now }
  else { s with seen := r.id, live := false, lookedAt := now }

/-- 5. What moves the average (`moves` in `average`): the newest publication, if it can be used and is not the one that
    is stored already. So each publication moves it at most once (`movesOnce` in `Proofs/AdapterRecord.lean`). -/
def WhatMovesTheAverage : Prop := ∀ (s : Side) (r : Reading), moves s r = true ↔
  r.ok = true ∧ s.seen ≤ r.id ∧ r.usable = true ∧ (s.price = 0 ∨ s.id < r.id)

/-- The price `p` of a publication, but at most `dev` basis points (rounded up) away from the average `a`. There is no
    limit with `dev = 0` or before the first average. -/
def capped (a p dev : Nat) : Nat :=
  if dev = 0 ∨ a = 0 then p
  else max (a - (a * dev + 9999) / 10000) (min p (a + (a * dev + 9999) / 10000))

/-- The average `a`, moved towards `c` by `alpha` basis points of the gap (rounded up). It becomes `c` itself for the
    first publication, with `alpha` at 100% or more, and with `alpha = 0` (an after-hours market without smoothing). -/
def blended (a c alpha : Nat) : Nat :=
  if a = 0 ∨ alpha = 0 ∨ 10000 ≤ alpha then c
  else if a ≤ c then a + ((c - a) * alpha + 9999) / 10000
  else a - ((a - c) * alpha + 9999) / 10000

/-- 6. By how much the average moves: first the price is limited (`capped`), then the average moves towards it
    (`blended`), and the slot is noted. Any other publication leaves the average as it is. -/
def TheNewAverage : Prop := ∀ (s : Side) (r : Reading) (a : Average) (alpha dev now : UInt64),
  let new := average s r a alpha dev now
  (moves s r = false → new = a) ∧
  (moves s r = true → a.value ≤ MAX_PRICE → r.price ≤ MAX_PRICE → dev ≤ BPS_DEN →
    new.value.toNat = blended a.value.toNat (capped a.value.toNat r.price.toNat dev.toNat) alpha.toNat ∧
    new.movedAt = now)

/-- What holds of every side, from the empty one on: the stored publication is not newer than the newest one seen, and a
    live price is the newest one and not 0. -/
def Sound (s : Side) : Prop := s.id ≤ s.seen ∧ (s.live = true → s.id = s.seen ∧ s.price ≠ 0)

/-- What Init writes: no publication yet. -/
def empty : Side := ⟨0, false, 0, 0, 0, 0, 0⟩

/-- A reading that can be used has a price. (Every reading does: `AdapterRead.Judged`.) -/
def Priced (r : Reading) : Prop := r.usable = true → r.price ≠ 0

/-- 7. Every side stays sound. So a live price is always the newest publication ever seen. The newest one seen and the
    stored one never go back (`seenGrows` and `neverBack` in `Proofs/AdapterRecord.lean`). -/
def StaysSound : Prop := Sound empty ∧ ∀ s r now, Priced r → Sound s → Sound (record s r now)

/-- 8. There are examples that work, for each format and both sides. -/
def SomeCallSucceeds : Prop := ∀ kind : UInt8, kind < 8 → ∃ d : Record, d.kind = kind ∧ d.ok

def Promises : Prop :=
  WhoCan ∧ NotesTheFeed ∧ NothingElse ∧ WhatIsNoted ∧ WhatMovesTheAverage ∧ TheNewAverage ∧
  StaysSound ∧ SomeCallSucceeds
end Percolator.Oracles.Audit.AdapterRecord
