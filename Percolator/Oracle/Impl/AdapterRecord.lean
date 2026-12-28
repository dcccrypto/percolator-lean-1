import Percolator.Oracle.Impl.AdapterCrank
import Percolator.Oracle.Impl.AdapterRead

/-!
# Percolator.Oracle.Impl.AdapterRecord

Recording one side, as one declared handler per feed format and side. Accounts:
`0: adapter (W)`, `1: feed`. Instruction: `[2, format + 4 * side]` (`side`: 0 base, 1 quote).
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.OracleAdapter

/-- One side and the average, before or after a record. -/
structure Recorded where
  side    : Side
  average : Average

structure RecordView where
  before  : Recorded
  alpha   : UInt64
  maxDev  : UInt64
  reading : Reading

/-- The adapter and feed of one side, in format `format`. `quote` is fixed per handler. -/
@[inline] def recordRead (quote : Bool) (format : UInt8) (time slot : UInt64)
    (read : Limits → Query (Fin 2) 2 Reading) : Query (Fin 2) 2 RecordView := do
  let flags ← Query.byte 0 Rec.Adapter.flagsOff
  Query.check (!quote || (flags &&& FLAG_HAS_QUOTE) != 0) Err.invalidInstructionData
  let kind ← Query.byte 0 (if quote then Rec.Adapter.quoteFeedTypeOff else Rec.Adapter.feedTypeOff)
  Query.check (kind == format) OErr.badFeedFormat
  Query.check (← Query.same (.account 1)
    (.field 0 (if quote then Rec.Adapter.quoteFeedOff else Rec.Adapter.feedAccountOff))) OErr.feedMismatch
  Query.check (← Query.same (.owner 1)
    (.field 0 (if quote then Rec.Adapter.quoteFeedOwnerOff else Rec.Adapter.feedOwnerOff))) Err.illegalOwner
  let side ← sideQ 0 (if quote then Rec.Adapter.quoteSeenOff else Rec.Adapter.baseSeenOff)
  let value ← Query.word 0 Rec.Adapter.averageOff
  let movedAt ← Query.word 0 Rec.Adapter.movedAtOff
  let alpha ← Query.word 0 Rec.Adapter.ewmaAlphaBpsOff
  let maxDev ← Query.word 0 Rec.Adapter.ewmaMaxDevBpsOff
  let maxAge ← Query.word 0 Rec.Adapter.maxFeedAgeOff
  let maxConf ← Query.word 0 Rec.Adapter.maxConfBpsOff
  let reading ← read ⟨⟨slot, time⟩, maxAge, maxConf⟩
  return ⟨⟨side, ⟨value, movedAt⟩⟩, alpha, maxDev, reading⟩

/-! The record step, word by word: the certifier follows selects between words, not between
records. `after_eq` states what it computes. -/

@[inline] def pick (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

@[inline] def recordWords (s : Side) (r : Reading) (slot : UInt64) : Side :=
  -- a publication at least as new as every one before, and then a usable one
  let newest := r.ok && decide (s.seen ≤ r.id)
  let stored := newest && r.usable
  ⟨pick newest r.id s.seen,
    pick (newest || !r.ok) (pick stored 1 0) (if s.live then 1 else 0) != 0,
    pick stored r.id s.id, pick stored r.price s.price, pick stored r.conf s.conf,
    pick stored r.time s.time, slot⟩

/-- Only the base side moves the average. -/
@[inline] def RecordView.after (quote : Bool) (v : RecordView) (slot : UInt64) : Recorded :=
  let b := v.before
  let moved := !quote && moves b.side v.reading
  let next := Percolator.OracleAdapter.ewmaBlendU64 b.average.value
    (limitDeviation b.average.value v.reading.price v.maxDev) v.alpha
  ⟨recordWords b.side v.reading slot,
    ⟨pick moved next b.average.value, pick moved slot b.average.movedAt⟩⟩

@[inline] def putSide (at_ : UInt64) (s : Side) (w : Writes) : Writes :=
  w |>.put (at_ + SideOff.seen) s.seen
    |>.put (at_ + SideOff.live) (if s.live then 1 else 0)
    |>.put (at_ + SideOff.id) s.id
    |>.put (at_ + SideOff.price) s.price
    |>.put (at_ + SideOff.conf) s.conf
    |>.put (at_ + SideOff.time) s.time
    |>.put (at_ + SideOff.lookedAt) s.lookedAt

@[inline] def recordHandler (quote : Bool) (format : UInt8)
    (read : Limits → Query (Fin 2) 2 Reading) (time slot : UInt64) :
    LeanSVM.Verify.Handler 1 (Fin 2) 2 RecordView Recorded where
  targets := fun _ => 0
  specs :=
    [(0, { writable := true, owner := .program, minSize := Rec.Adapter.size,
           exactSize := some Rec.Adapter.size, tag := some (0, MAGIC_ADAPTER) })]
  errAlias := PErr.aliasedAccounts
  read := recordRead quote format time slot read
  compute := fun v slot => Query.Scalar.pure (v.after quote slot)
  fields := fun _ _ _ r =>
    putSide (if quote then Rec.Adapter.quoteSeenOff else Rec.Adapter.baseSeenOff) r.side <|
      Writes.nil |>.put Rec.Adapter.averageOff r.average.value |>.put Rec.Adapter.movedAtOff r.average.movedAt
  event := fun _ slot r => ⟨2, r.average.value, slot, r.side.price, r.side.seen⟩

end Percolator.Oracle
