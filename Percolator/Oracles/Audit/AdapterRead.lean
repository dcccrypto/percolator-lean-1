import LeanSVM.Verify.DslArithU128
import Percolator.Oracle.Impl.AdapterRead

/-!
# Percolator.Oracles.Audit.AdapterRead

What both oracle programs read from a feed account, per format: `see…` gives a `Seen` that says what
the account's bytes say. Each sentence also says that reading never fails once the account is large
enough, so no content can block a record. `judge` and the last two sentences are the adapter's; its
account is 0 and its feed account 1.

WARNING: Switchboard and Custom feeds count age in slots only. After a halt of the chain, a price from before the halt
is as old as the few slots since the restart. Solana's `LastRestartSlot` would tell; no program here reads it.
WARNING: Pyth and Chainlink count age in Unix seconds against Solana's clock, which after a restart still shows the
time before the halt for a while (two blocks on 6 February 2024). Until it moves, a price from before the halt is
fresh.
WARNING: a clock more than 30 seconds behind real time refuses a new publication as ahead of it. An older Pyth
publication can then be brought and reads as 0 seconds old; a Chainlink feed holds only its newest report.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterRead

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.OracleAdapter Percolator.Oracle

/-- A price that can be used: in `(0, MAX_PRICE]`. -/
def Priced (price : Nat) : Prop := 0 < price ∧ price ≤ 1000000000000

/-- `s` reports a publication: `wellFormed` decides `s.formed`; then `inTime` decides `s.dated`, and
`id` is its number. Price and confidence in E6 are `price` and `conf` as far as they matter: the
price is usable if `price` is and then is that; a confidence up to the price is that, and one above
the price reads as above it. -/
structure Says (s : Seen) (wellFormed inTime : Prop) (id time : UInt64) (price conf : Nat) : Prop where
  formed : s.formed = true ↔ wellFormed
  dated  : wellFormed → (s.dated = true ↔ inTime)
  id     : wellFormed → s.id = id ∧ s.time = time
  priced : wellFormed → (Priced s.price.toNat ↔ Priced price)
  values : wellFormed → Priced price → s.price.toNat = price ∧ (conf ≤ price → s.conf.toNat = conf) ∧
    (price < conf → price < s.conf.toNat)

/-- The custom feed: magic `FEED`, E6 price and confidence, published at a slot, which is also the
publication's number. In time: published by now. -/
def Custom : Prop :=
  ∀ (n l : Nat) (i : Fin n) (now : Now) (x : Inputs (Fin n)),
    FeedOff.size ≤ UInt64.ofNat (x.acct i).data.size →
    let data := (x.acct i).data
    let price := byteArrayReadU64 data 8
    let conf := byteArrayReadU64 data 16
    let slot := byteArrayReadU64 data 24
    ∃ s, (seeCustom (l := l) i now).eval x = .ok s ∧
      Says s (byteArrayReadU32 data 0 = MAGIC_FEED) (slot ≤ now.slot) slot slot price.toNat conf.toNat

/-- A Pyth price update. Formed: full verification, the feed id at `fid` if `pin`, a positive price
with an exponent in `[-18, 6]`. In time: not before 1970, at most 30 s ahead, posted by now. Price and
confidence in E6 are rounded down and up; the number is the publish time. -/
def Pyth : Prop :=
  ∀ (n l : Nat) (i : Fin n) (now : Now) (pin : Bool) (fid : Key (Fin n)) (x : Inputs (Fin n)),
    PythOff.minSize ≤ UInt64.ofNat (x.acct i).data.size →
    let data := (x.acct i).data
    let price := byteArrayReadU64 data 73
    let conf := byteArrayReadU64 data 81
    let expo := byteArrayReadU32 data 89
    let time := byteArrayReadU64 data 93
    ∃ s, (seePyth (l := l) i now pin fid).eval x = .ok s ∧
      Says s
        (byteArrayReadU64 data 0 = DISC_PYTH_V2 ∧ byteArrayRead data 40 = 1 ∧
          (pin = true → (Key.field i PythOff.feedId).get x = fid.get x) ∧
          0 < price.toNat ∧ price.toNat < 2 ^ 63 ∧
          -18 ≤ DslArithU128.i32Val expo ∧ DslArithU128.i32Val expo ≤ 6)
        (time.toNat < 2 ^ 63 ∧ now.time.toNat < 2 ^ 63 ∧ time.toNat ≤ now.time.toNat + 30 ∧
          byteArrayReadU64 data 125 ≤ now.slot)
        time time (DslArithU128.scaleE6SpecNat price.toNat expo false)
        (DslArithU128.scaleE6SpecNat conf.toNat expo true)

/-- The newest report of a Chainlink ring buffer: version 2, a positive answer with at most 18
decimals. In time: clock not before 1970, the report's Unix timestamp (`u32`) at most 30 s ahead,
and posted by now. Its number is the round; its time is that Unix timestamp; it has no confidence.
The account has to hold that report. -/
def Chainlink : Prop :=
  ∀ (n l : Nat) (i : Fin n) (now : Now) (x : Inputs (Fin n)),
    let data := (x.acct i).data
    let len := (byteArrayReadU32 data 148).toUInt64
    let index := if len = 0 then 0 else ((byteArrayReadU32 data 152).toUInt64 + len - 1) % len
    let entry := 200 + index * 48
    248 ≤ UInt64.ofNat data.size → entry + 48 ≤ UInt64.ofNat data.size →
    let dec := byteArrayRead data 138
    let round := byteArrayReadU32 data 143
    let slot := byteArrayReadU64 data entry.toNat
    let time := (byteArrayReadU32 data (entry + 8).toNat).toUInt64
    let lo := byteArrayReadU64 data (entry + 16).toNat
    let hi := byteArrayReadU64 data (entry + 24).toNat
    ∃ s, (seeChainlink (l := l) i now).eval x = .ok s ∧
      Says s
        (byteArrayReadU64 data 0 = DISC_CHAINLINK ∧ byteArrayRead data 8 = 2 ∧ round ≠ 0 ∧
          len ≠ 0 ∧ hi.toNat < 2 ^ 63 ∧ (hi ≠ 0 ∨ lo ≠ 0) ∧ dec ≤ 18)
        (now.time.toNat < 2 ^ 63 ∧ time.toNat ≤ now.time.toNat + 30 ∧ slot ≤ now.slot)
        round.toUInt64 time
        (DslArithU128.scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) (0 - dec.toUInt32) false) 0

/-- A Switchboard result: samples, a positive value and a non-negative deviation in 18 decimals,
from a slot after 0, which is also its number. In time: that slot is not after now. -/
def Switchboard : Prop :=
  ∀ (n l : Nat) (i : Fin n) (now : Now) (x : Inputs (Fin n)),
    SwitchboardOff.minSize ≤ UInt64.ofNat (x.acct i).data.size →
    let data := (x.acct i).data
    let lo := byteArrayReadU64 data 2264
    let hi := byteArrayReadU64 data 2272
    let stdLo := byteArrayReadU64 data 2280
    let stdHi := byteArrayReadU64 data 2288
    let slot := byteArrayReadU64 data 2368
    ∃ s, (seeSwitchboard (l := l) i now).eval x = .ok s ∧
      Says s
        (byteArrayReadU64 data 0 = DISC_SWITCHBOARD ∧ byteArrayRead data 2360 ≠ 0 ∧ slot ≠ 0 ∧
          hi.toNat < 2 ^ 63 ∧ (hi ≠ 0 ∨ lo ≠ 0) ∧ stdHi.toNat < 2 ^ 63)
        (slot ≤ now.slot) slot slot ((hi.toNat * 2 ^ 64 + lo.toNat) / 10 ^ 12)
        ((stdHi.toNat * 2 ^ 64 + stdLo.toNat + 10 ^ 12 - 1) / 10 ^ 12)

/-- A price of this time is at most `maxAge` old. A Pyth or Chainlink feed counts in seconds, and may be 30 ahead.
Custom and Switchboard count in slots, and are never ahead. -/
def Young (pyth : Bool) (now : Now) (maxAge time : UInt64) : Prop :=
  if pyth then time.toNat ≤ now.time.toNat + 30 ∧ now.time.toNat ≤ time.toNat + maxAge.toNat
  else time.toNat ≤ now.slot.toNat ∧ now.slot.toNat ≤ time.toNat + maxAge.toNat

/-- Usable by the adapter: a usable price, young enough by the feed's own time, narrow enough. -/
def Usable (pyth : Bool) (lim : Limits) (time : UInt64) (price conf : Nat) : Prop :=
  Priced price ∧ Young pyth lim.now lim.maxAge time ∧
    lim.maxConf ≤ 10000 ∧ conf ≤ price * lim.maxConf.toNat / 10000

/-- How the adapter judges what it saw: the reading is `ok` if formed and in time, and an `ok` one
carries the values and is usable if `Usable`. -/
def Judged : Prop :=
  ∀ (pyth : Bool) (lim : Limits) (s : Seen),
    let r := judge pyth lim s
    (r.ok = true ↔ s.formed = true ∧ s.dated = true) ∧
    (r.ok = true → r.id = s.id ∧ r.time = s.time ∧ r.price = s.price ∧ r.conf = s.conf ∧
      (r.usable = true ↔ Usable pyth lim s.time s.price.toNat s.conf.toNat))

/-- A reading is its feed account seen and judged. A Pyth side pins the id in its own field, if its
pin flag is set. -/
def Reads : Prop :=
  ∀ (l : Nat) (lim : Limits) (x : Inputs (Fin 2)),
    (judged (l := l) false (seeCustom 1) lim).eval x =
      ((seeCustom (l := l) 1 lim.now).eval x).map (judge false lim) ∧
    (judged (l := l) true (seeChainlink 1) lim).eval x =
      ((seeChainlink (l := l) 1 lim.now).eval x).map (judge true lim) ∧
    (judged (l := l) false (seeSwitchboard 1) lim).eval x =
      ((seeSwitchboard (l := l) 1 lim.now).eval x).map (judge false lim) ∧
    ∀ quote : Bool,
      let pin := (byteArrayRead (x.acct 0).data 7 &&& (if quote then FLAG_PIN_QFID else FLAG_PIN_FID)) != 0
      let fid := .field 0 (if quote then Rec.Adapter.quoteFeedIdOff else Rec.Adapter.feedIdOff)
      (pythReading (l := l) lim quote).eval x =
        ((seePyth (l := l) 1 lim.now pin fid).eval x).map (judge true lim)

structure ReadPromises : Prop where
  custom      : Custom
  pyth        : Pyth
  chainlink   : Chainlink
  switchboard : Switchboard
  judged      : Judged
  reads       : Reads

end Percolator.Oracles.Audit.AdapterRead
