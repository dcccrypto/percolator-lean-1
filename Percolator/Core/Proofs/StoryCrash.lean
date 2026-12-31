import Percolator.Core.Proofs.StoryRest

/-!
# Another end of the history of Core: the price runs away, and the market ends

After the trade the price rises to 1.713822, and nobody is refreshed in between. Ann has won 713.822 then, and the
cross-margin buffer lends all of it. Bob had only 609: he is broke. The bankruptcy buffer pays its 100 for him, so it is
empty and the market winds down. 4.822 of the loan are not paid back. Ann's position is cleared, and the market is
resolved.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-! ### The stages -/

/-- The market at this price, while Ann and Bob hold 1000 coins each. -/
def pricedAt (slot price : Nat) : Body := marketOf 1 [(280, price), (288, slot), (296, 2 ^ 62),
  (304, 2 ^ 62 + price * 10000), (312, 2 ^ 62 - price * 10000), (320, 1000000000), (328, 1000000000),
  (336, 1000000000), (344, 1000000000), (352, 2), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)]

/-- In slot `now`, with the price of slot `slot`. -/
def climbed (now : UInt64) (slot price : Nat) : World := { traded with slot := now, market := pricedAt slot price }

def top : World := climbed 1022 1022 1713822

/-- Op 10: Ann has won 713.822, and the cross-margin buffer lends it. -/
def lent : World := { top with
    market := marketOf 1 [(280, 1713822), (288, 1022), (296, 2 ^ 62),
      (304, 2 ^ 62 + 17138220000), (312, 2 ^ 62 - 17138220000), (320, 1000000000), (328, 1000000000),
      (336, 1000000000), (344, 1000000000), (352, 2), (368, 886178000), (384, 713822000), (392, 100000000),
      (400, 2000000), (440, 1001)]
    ann := portfolioOf 21 [
      (104, 855911000), (112, 856911000), (120, 856911000), (128, 1028293200), (136, 257), (144, 1), (152, 18),
      (184, 1000000000), (192, 2 ^ 62 + 17138220000), (208, 856911000), (216, 1028293200), (224, 856911000)] }

/-- Op 12: Bob is broke, and his position is closed. The bankruptcy buffer is empty, so the market winds down. -/
def broken : World := { lent with
    market := marketWith 1 1 [(280, 1713822), (288, 1022), (296, 2 ^ 62),
      (304, 2 ^ 62 + 17138220000), (312, 2 ^ 62 - 17138220000), (320, 1000000000), (336, 1000000000), (352, 1),
      (368, 1595178000), (384, 4822000), (400, 2000000), (440, 1001), (456, 1022)]
    bob := ⟨program, 10000000, words 904 [(0, 5625366096), (8, 10), (40, 29)]⟩ }

/-- Op 13: Ann's position is closed too. Her money is free. -/
def cleared : World := { broken with
    market := marketWith 1 1 [(280, 1713822), (288, 1022), (296, 2 ^ 62),
      (304, 2 ^ 62 + 17138220000), (312, 2 ^ 62 - 17138220000), (368, 1595178000), (384, 4822000), (400, 2000000),
      (440, 1001), (456, 1022)]
    ann := portfolioOf 21 [(104, 1712822000)] }

/-- One slot later. A market is not resolved in the slot in which it started to wind down. -/
def slotAfter : World := { cleared with slot := 1023 }

/-- Op 16: the end. What is still lent is written off. -/
def ended : World := { slotAfter with
    market := marketWith 1 2 [(280, 1713822), (288, 1022), (296, 2 ^ 62),
      (304, 2 ^ 62 + 17138220000), (312, 2 ^ 62 - 17138220000), (368, 1595178000), (400, 2000000), (440, 1001),
      (456, 1022)] }

end Percolator.Core.Proofs.Story
