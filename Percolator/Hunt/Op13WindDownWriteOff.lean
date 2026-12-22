import Percolator.Hunt.Common

/-!
Op 13 `ClearDeadLeg` on a WINDDOWN market writes a leg's shortfall off to that market's
buffer while the same portfolio holds a sibling lock and gain that cover it.

Alice: long 2 on W (WINDDOWN, frozen K: her leg is down 15), short 2 on E (ACTIVE, fresh,
posPnl 21, lockedMm 10). capital 0. W leg lockedMm 10. Settled portfolio equity
= 0 + (10 - 15) + (10 + 21) = 26 >= totalMm 20, yet Op 13 charges W.buffer 5.
-/
namespace Percolator.Hunt.Op13
open LeanSVM LeanSVM.Verify Percolator

abbrev pid : Pubkey := ⟨1, 0, 0, 0⟩
abbrev dexK : Pubkey := ⟨10, 0, 0, 0⟩
abbrev wK : Pubkey := ⟨11, 0, 0, 0⟩
abbrev pflK : Pubkey := ⟨12, 0, 0, 0⟩
abbrev ownK : Pubkey := ⟨13, 0, 0, 0⟩
abbrev eK : Pubkey := ⟨21, 0, 0, 0⟩

def curSlot : UInt64 := 1000
def U : UInt64 := 1_000_000  -- 1 unit / $1 at E6

def dexAcct : ChainAcct :=
  ⟨dexK, pid, 1, patch Dex.size.toNat ([(0, [0x50, 0x44, 0x45, 0x58])] ++
    u64s [(88, 1000 * U), (96, 100 * U), (128, 10 * U)]), false⟩

/-- Market with both sides at 2 units, mark $100, IM 10%, MM 5%. -/
def mktAcct (key : Pubkey) (status : UInt8) (mid lastOracle kL kS posTot buffer : UInt64) : ChainAcct :=
  ⟨key, pid, 1, patch Market.size.toNat ([(0, [0x4D, 0x4B, 0x54, 0x50, status]), (16, pk dexK)] ++
    u64s [(8, mid), (80, 100 * U), (88, lastOracle), (112, 100), (128, 1000), (136, 500), (144, 50),
          (168, 1000 * U), (192, posTot), (208, 2 * U), (216, 2 * U), (224, 2 * U), (232, 2 * U),
          (240, ADL_ONE), (248, ADL_ONE), (256, kL), (264, kS), (288, 2), (296, 1), (400, buffer)]), false⟩

def dK : UInt64 := 75_000_000_000  -- loss = 2e6 * dK / 1e10 = 15e6

def wAcct : ChainAcct := mktAcct wK STATUS_WINDDOWN 1 500 (K_ZERO - dK) (K_ZERO + dK) 0 (10 * U)
def eAcct : ChainAcct := mktAcct eK STATUS_ACTIVE 2 (curSlot - 1) K_ZERO K_ZERO (21 * U) 0

def leg (base : Nat) (side : UInt8) (mid : UInt64) (mk : Pubkey) (entryK posPnl lastRefresh : UInt64) :
    List (Nat × List UInt8) :=
  [(base, [1, side]), (base + 16, pk mk)] ++
    u64s [(base + 8, mid), (base + 48, 2 * U), (base + 56, entryK), (base + 64, posPnl),
          (base + 72, 10 * U), (base + 80, 20 * U), (base + 88, lastRefresh), (base + 96, 10 * U)]

def pflAcct : ChainAcct :=
  ⟨pflK, pid, 1, patch PflOff.size.toNat ([(0, [0x50, 0x46, 0x4C, 0x4F]), (24, pk dexK), (56, pk ownK)] ++
    u64s [(16, 20 * U), (88, 0), (96, 20 * U), (104, 40 * U)] ++
    leg 144 SIDE_LONG 1 wK K_ZERO 0 0 ++
    leg 248 SIDE_SHORT 2 eK K_ZERO (21 * U) curSlot), false⟩

def chain0 : Chain := WitnessAuto.mkChain curSlot [dexAcct, wAcct, eAcct, pflAcct]

/-- Op 13 accounts: dex, W, pfl (writable) + trailing E (read-only) for the freshness walk. -/
def metas : List TxAccMeta := [⟨dexK, true⟩, ⟨wK, true⟩, ⟨pflK, true⟩, ⟨eK, false⟩]

def result : UInt64 × Chain := runIx pid chain0 metas [] ⟨#[IxOp.clearDeadLeg]⟩

/-- Pre-state settled portfolio equity (capital + Σ lockedMm + Σ posPnl − W loss), in atoms. -/
def preSettledEquity : Int := 0 + (10 + 21 + 10 : Int) * 1_000_000 - 15_000_000
def preTotalMm : Nat := (hdr? chain0 pflK).totalMm.toNat

#eval (result.1, (mkt? chain0 wK).buffer, (mkt? result.2 wK).buffer, (mkt? result.2 wK).cumBadDebtPaid,
  (leg? result.2 pflK 1).lockedMm, (leg? result.2 pflK 1).posPnl, (hdr? result.2 pflK).capital,
  preSettledEquity, preTotalMm)

/-- The write-off happens although the portfolio covers the loss with equity to spare. -/
theorem op13_winddown_writes_off_covered_loss :
    result.1 = 0 ∧
    (mkt? chain0 wK).buffer = 10_000_000 ∧ (mkt? result.2 wK).buffer = 5_000_000 ∧
    (mkt? result.2 wK).cumBadDebtPaid = 5_000_000 ∧
    (leg? result.2 pflK 1).lockedMm = 10_000_000 ∧ (leg? result.2 pflK 1).posPnl = 21_000_000 ∧
    preSettledEquity = 26_000_000 ∧ preTotalMm = 20_000_000 := by
  decide +kernel


/-- Her own exits on W both settle with `allowBankrupt = false`: RefreshLeg (Op 10) fails 107;
    Liquidate (Op 12) needs an ACTIVE market and fails 101. Op 13 is the only way out, and it writes off. -/
def refreshRc : UInt64 := (runIx pid chain0 [⟨dexK, true⟩, ⟨wK, true⟩, ⟨pflK, true⟩] [] ⟨#[IxOp.refreshLeg, 0]⟩).1

#eval refreshRc

theorem op13_only_exit : refreshRc = PErr.insufficientMargin := by decide +kernel

#print axioms op13_winddown_writes_off_covered_loss
#print axioms op13_only_exit

end Percolator.Hunt.Op13
