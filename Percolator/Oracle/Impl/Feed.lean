import LeanSVM.Verify.DslFeeds
import LeanSVM.Verify.DslArithU128
import Percolator.Oracle.Compiled
import Percolator.Layout
import Percolator.Oracle.Impl.Formats
import Percolator.Oracle.Impl.AdapterCrankPlan

/-!
# Percolator.Oracle.Impl.Feed

The four oracle account formats, for both oracle programs. Content never refuses, only an account
too small for its format: what is wrong with it is in the answer. The caller checks the account's
key and owner, and judges age and width.
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.OracleAdapter

/-- What a feed account holds. `formed`: it is a publication of the format. `dated`: it is not dated
in the future. `id` numbers the publication; `time` is the feed's own. `price` and `conf` are in E6:
a price that cannot be scaled below `MAX_PRICE` may read as 0, and a confidence above the price
reads as above it. -/
structure Seen where
  formed : Bool
  dated  : Bool
  id     : UInt64
  time   : UInt64
  price  : UInt64
  conf   : UInt64

variable {ι : Type} {l : Nat}

/-- What a confidence above the price reads as. -/
def WIDE : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- `10^n` for `n <= 12`. -/
@[inline] def pow10 (n : UInt64) : UInt64 := DslArithU128.pow10U64 n

@[inline] def seeCustom (i : ι) (now : Now) : Query ι l Seen := do
  Query.check ((← Query.size i) >= FeedOff.size) Err.accountDataTooSmall
  let magic ← Query.tag i FeedOff.magic
  let price ← Query.word i FeedOff.price
  let conf ← Query.word i FeedOff.conf
  let pub ← Query.word i FeedOff.publishSlot
  return ⟨magic == MAGIC_FEED, pub <= now.slot, pub, pub, price, conf⟩

/-- With `pin` the account's feed id has to be the 32 bytes at `fid`. The number of a publication is
its publish time. -/
@[inline] def seePyth (i : ι) (now : Now) (pin : Bool) (fid : Query.Key ι) : Query ι l Seen := do
  Query.check ((← Query.size i) >= PythOff.minSize) Err.accountDataTooSmall
  let disc ← Query.word i 0
  let level ← Query.byte i PythOff.verLevel
  let sameId ← Query.same (.field i PythOff.feedId) fid
  let price ← Query.word i PythOff.price
  let conf ← Query.word i PythOff.conf
  let expo ← Query.tag i PythOff.expo
  let time ← Query.word i PythOff.publishTime
  let posted ← Query.word i PythOff.postedSlot
  let neg := (expo &&& 0x80000000) != 0
  let size : UInt64 := (if neg then 0 - expo else expo).toUInt64
  let formed := disc == DISC_PYTH_V2 && level == 1 && (sameId || !pin) && price != 0 && (price >>> 63) == 0 &&
    size <= (if neg then 18 else 6)
  let dated := (time >>> 63) == 0 && (now.time >>> 63) == 0 &&
    (if time > now.time then time - now.time else 0) <= 30 && posted <= now.slot
  -- the scaled price is at most `MAX_PRICE` or too big to use; then it is not scaled at all
  -- the decimal shift of the scaling, 0 when it only divides
  let shift := if neg then (if size > 6 then 0 else 6 - size) else 6 + size
  let bound := if (if neg then size else 0) > 6 then 0xFFFFFFFFFFFFFFFF else pow10 (12 - shift)
  -- false unless `formed` and the price is within the bound; written with one comparison because
  -- the certifier does not follow `&&` here
  let fits := decide (price - 1 < (if formed then bound else 0))
  let p ← (scaleE6Shared (if fits then price else 0) expo false).query
  let c ← (scaleE6Shared (if conf <= price then (if fits then conf else 0) else 0) expo true).query
  return ⟨formed, dated, time, time, p, if conf <= price then c else WIDE⟩

/-- The latest transmission of the ring buffer. It has no confidence; its number is the round, and its time is the
transmission's Unix timestamp (`u32`). -/
@[inline] def seeChainlink (i : ι) (now : Now) : Query ι l Seen := do
  let size ← Query.size i
  Query.check (size >= ChainlinkOff.headerTotal + ChainlinkOff.entrySize) Err.accountDataTooSmall
  let disc ← Query.word i 0
  let version ← Query.byte i ChainlinkOff.version
  let dec ← Query.byte i ChainlinkOff.decimals
  let round ← Query.tag i ChainlinkOff.latestRoundId
  let len ← Query.tag i ChainlinkOff.liveLength
  let cur ← Query.tag i ChainlinkOff.liveCursor
  let index := if len == 0 then 0 else (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64
  let entry := ChainlinkOff.headerTotal + index * ChainlinkOff.entrySize
  Query.check (size >= entry + ChainlinkOff.entrySize) Err.accountDataTooSmall
  let pub ← Query.word i (entry + ChainlinkOff.entrySlot)
  let ts ← Query.tag i (entry + ChainlinkOff.entryTimestamp)
  let time := ts.toUInt64
  let lo ← Query.word i (entry + ChainlinkOff.entryAnswerLo)
  let hi ← Query.word i (entry + ChainlinkOff.entryAnswerHi)
  let formed := disc == DISC_CHAINLINK && version == 2 && round != 0 && len != 0 && (hi >>> 63) == 0 &&
    (hi != 0 || lo != 0) && dec <= 18
  let dated := (now.time >>> 63) == 0 &&
    (if time > now.time then time - now.time else 0) <= 30 && pub <= now.slot
  let d := dec.toUInt64
  let fits := formed && (if d <= 6 then hi == 0 && lo <= pow10 (6 + d) else hi < pow10 (d - 6))
  let p ← (scaleU128Shared (if fits then hi else 0) (if fits then lo else 0)
    (0 - dec.toUInt32) false).query
  return ⟨formed, dated, round.toUInt64, time, p, 0⟩

/-- A result with 18 decimals; its number is its slot. -/
@[inline] def seeSwitchboard (i : ι) (now : Now) : Query ι l Seen := do
  Query.check ((← Query.size i) >= SwitchboardOff.minSize) Err.accountDataTooSmall
  let disc ← Query.word i 0
  let lo ← Query.word i SwitchboardOff.resValLo
  let hi ← Query.word i SwitchboardOff.resValHi
  let stdLo ← Query.word i SwitchboardOff.resStdLo
  let stdHi ← Query.word i SwitchboardOff.resStdHi
  let samples ← Query.byte i SwitchboardOff.numSamples
  let pub ← Query.word i SwitchboardOff.resSlot
  let formed := disc == DISC_SWITCHBOARD && samples != 0 && pub != 0 && (hi >>> 63) == 0 &&
    (hi != 0 || lo != 0) && (stdHi >>> 63) == 0
  let fits := formed && hi < 999999999999
  let narrow := stdHi < hi || (stdHi == hi && stdLo <= lo)
  let p ← (scaleU128Shared (if fits then hi else 0) (if fits then lo else 0)
    (0 - 18) false).query
  let c ← (scaleU128Shared (if fits && narrow then stdHi else 0) (if fits && narrow then stdLo else 0)
    (0 - 18) true).query
  return ⟨formed, pub <= now.slot, pub, pub, p, if narrow then c else WIDE⟩

end Percolator.Oracle
