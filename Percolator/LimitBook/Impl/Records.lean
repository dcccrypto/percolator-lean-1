import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# The Limit order book's accounts and instruction data

A book is 896 bytes: a `Head`, eight `Quote` answers at `16 + 16 * j` and eight `Order`s at `256 + 80 * i`.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator

/-- Start of a book: the reply header and who the book belongs to. -/
svm_struct Head marker "MRET" error Percolator.PErr.invalidMagic where
  | status          : u32    @ 4
  | seq             : u64    @ 8
  | owner           : pubkey @ 144
  | percolatorProg  : pubkey @ 176
  | dex             : pubkey @ 208
  | unused1         : u64    @ 240
  | unused2         : u64    @ 248

/-- The answer to one offer, at `16 + 16 * j`. -/
svm_struct Quote unmarked where
  | price : u64 @ 0
  | qty   : u64 @ 8

/-- One of the eight orders, at `256 + 80 * i`. -/
svm_struct Order unmarked where
  | active       : u8  @ 0
  | kind         : u8  @ 1
  | buys         : u8  @ 2
  | flags        : u8  @ 3
  | link         : u8  @ 4
  | reserved1    : u8  @ 5
  | reserved2    : u8  @ 6
  | reserved3    : u8  @ 7
  | market       : u64 @ 8
  | limit        : u64 @ 16
  | trigger      : u64 @ 24
  | remaining    : u64 @ 32
  | expiry       : u64 @ 40
  | param        : u64 @ 48
  | lastFill     : u64 @ 56
  | unused1      : u64 @ 64
  | unused2      : u64 @ 72

/-- What `PlaceOrder` asks for. The fields are not aligned, so this is a plain struct. -/
svm_struct Request where
  slot    : u8  @ 1
  kind    : u8  @ 2
  buys    : u8  @ 3
  flags   : u8  @ 4
  link    : u8  @ 5
  market  : u64 @ 6
  limit   : u64 @ 14
  trigger : u64 @ 22
  qty     : u64 @ 30
  expiry  : u64 @ 38
  param   : u64 @ 46

def NONE : UInt8 := 0xFF
def LIMIT : UInt8 := 0
def STOP : UInt8 := 1
def TAKE : UInt8 := 2
def TRAILING : UInt8 := 3
def TWAP : UInt8 := 4
def POST_ONLY : UInt8 := 1
def ALL_OR_NOTHING : UInt8 := 2
def REDUCE_ONLY : UInt8 := 4
def BETTER_PRICE : UInt8 := 8
/-- Set by the program after the first fill of a stop, take-profit or trailing order. -/
def FIRED : UInt8 := 16
/-- `expiry` is a Unix timestamp in seconds, not a slot. -/
def EXPIRY_UNIX : UInt8 := 32
/-- Flag bits that the owner sets at `PlaceOrder` (`FIRED` is the program's own). -/
def USER_FLAGS : UInt8 := 0x2F

/-- No order of the book can answer an offer. -/
def noMatchingOrder : UInt64 := 301

/-- Where order `i` starts. -/
@[inline] def orderAt (i : UInt64) : UInt64 := 256 + 80 * i

/-- The size of a book. -/
abbrev bookSize : UInt64 := 896

end Percolator.LimitBook
