import Percolator.Layout

/-!
# Percolator.Oracle.Impl.Formats

What the two oracle programs read: the feed formats, the adapter account, their constants and error codes.
-/

namespace Percolator.OracleAdapter

open LeanSVM
open Percolator

def MAGIC_ADAPTER : UInt32 := 0x5044414F -- "OADP"
def MAGIC_FEED    : UInt32 := 0x44454546 -- "FEED"
def TAG_ORAC_AUTH : UInt32 := 0x6361726F -- "orac"

/-- Upper bound on adapter `maxFeedAge` (slots/seconds). `Market.maxStaleness` has its own, larger bound. -/
def MAX_ORACLE_STALENESS : UInt64 := 9_000

/-- Supported on-chain oracle account formats. -/
def FEED_CUSTOM      : UInt8 := 0
def FEED_PYTH_V2     : UInt8 := 1
def FEED_CHAINLINK   : UInt8 := 2
def FEED_SWITCHBOARD : UInt8 := 3

/-- Feeds whose age is counted in Unix seconds (Pyth and Chainlink); Custom and Switchboard count in slots. -/
@[inline] def usesUnixTime (kind : UInt8) : Bool :=
  kind == FEED_PYTH_V2 || kind == FEED_CHAINLINK

/-- Exact Anchor 8-byte account discriminators (`sha256("account:<Name>")[..8]` LE). -/
def DISC_PYTH_V2     : UInt64 := 0xCDF47E9D6323F122 -- sha256("account:PriceUpdateV2")[..8]
def DISC_CHAINLINK   : UInt64 := 0x754981804245B360 -- sha256("account:Transmissions")[..8]
def DISC_SWITCHBOARD : UInt64 := 0x28DBD70AC46C1BC4 -- sha256("account:PullFeedAccountData")[..8]

/-- Adapter flag bits (`Rec.Adapter.flagsOff`). -/
def FLAG_HAS_QUOTE : UInt8 := 1
def FLAG_PIN_FID   : UInt8 := 2
def FLAG_PIN_QFID  : UInt8 := 4
def FLAG_HYBRID_AH : UInt8 := 8  -- Hybrid after-hours EWMA fallback when base feed is stale/wide-conf

namespace OErr
  def feedStale       : UInt64 := 300
  def feedWideConf    : UInt64 := 301
  def feedMismatch    : UInt64 := 302
  def progMismatch    : UInt64 := 303
  def badFeedFormat   : UInt64 := 304
  def badFeedId       : UInt64 := 305
end OErr

namespace FeedOff
  def size        : UInt64 := 32
  def magic       : UInt64 := 0  -- u32 ("FEED")
  def price       : UInt64 := 8  -- u64 (E6)
  def conf        : UInt64 := 16 -- u64 (E6)
  def publishSlot : UInt64 := 24 -- u64
end FeedOff

/- Exact Pyth `PriceUpdateV2` offsets (`verification_level == Full` (1 byte at 40)). -/
namespace PythOff
  def minSize     : UInt64 := 133
  def verLevel    : UInt64 := 40  -- u8 (1 = Full)
  def feedId      : UInt64 := 41  -- [u8; 32]
  def price       : UInt64 := 73  -- i64 LE
  def conf        : UInt64 := 81  -- u64 LE
  def expo        : UInt64 := 89  -- i32 LE
  def publishTime : UInt64 := 93  -- i64 LE
  def postedSlot  : UInt64 := 125 -- u64 LE
end PythOff

/- Exact Chainlink Solana OCR2 `Transmissions` offsets (`HEADER_SIZE = 192`, `Transmission = 48 B`). -/
namespace ChainlinkOff
  def headerTotal   : UInt64 := 200 -- 8-byte discriminator + 192-byte header
  def entrySize     : UInt64 := 48  -- sizeof(Transmission)
  def version       : UInt64 := 8   -- u8 (must be 2)
  def decimals      : UInt64 := 138 -- u8
  def latestRoundId : UInt64 := 143 -- u32
  def liveLength    : UInt64 := 148 -- u32
  def liveCursor    : UInt64 := 152 -- u32
  def entrySlot      : UInt64 := 0   -- u64 inside Transmission
  def entryTimestamp : UInt64 := 8   -- u32 inside Transmission (followed by 4 B padding)
  def entryAnswerLo  : UInt64 := 16  -- i128 low 64 bits
  def entryAnswerHi  : UInt64 := 24  -- i128 high 64 bits
end ChainlinkOff

/- Exact Switchboard On-Demand `PullFeedAccountData` offsets (`PRECISION = 18`). -/
namespace SwitchboardOff
  def minSize     : UInt64 := 2392 -- 8 + 2256 + 128 (`CurrentResult` end)
  def resValLo    : UInt64 := 2264 -- i128 low 64 bits (`CurrentResult.value`)
  def resValHi    : UInt64 := 2272 -- i128 high 64 bits
  def resStdLo    : UInt64 := 2280 -- i128 low 64 bits (`CurrentResult.std_dev`)
  def resStdHi    : UInt64 := 2288 -- i128 high 64 bits
  def numSamples  : UInt64 := 2360 -- u8 (`CurrentResult.num_samples`)
  def resSlot     : UInt64 := 2368 -- u64 (`CurrentResult.slot`)
end SwitchboardOff

end Percolator.OracleAdapter

namespace Percolator.EwmaOracle

/-- "ewma", the first signer seed. -/
def TAG_EWMA_AUTH : UInt32 := 0x616D7765

end Percolator.EwmaOracle
