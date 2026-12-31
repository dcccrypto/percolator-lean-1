import Percolator.Core.Proofs.DeadSideEnds
import Percolator.Core.Proofs.StoryCrashEnd

/-!
# Another end: a market without contracts

As in the crash, the price rises and nobody is refreshed, but it stops at 1.65. Bob has lost 650 dollars and has 609.
Anybody closes his position, and the bankruptcy buffer pays the missing 41 of its 100. So the market stays active.
Nobody has a contract now, but Ann still has all her units, so the market takes no new position until hers is cleared.
`Exit.MarketOpensAgain` asks nothing more there, so at most two calls that nobody signs do that (`opensAgain`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- The last price is 1.65. -/
def halted : World := climbed 1026 1026 1650000

/-- Op 12: Bob is broke, and his position is closed. The bankruptcy buffer has 59 dollars left. -/
def emptied : World := { halted with
    market := marketOf 1 [(280, 1650000), (288, 1026), (296, 2 ^ 62), (304, 2 ^ 62 + 16500000000),
      (312, 2 ^ 62 - 16500000000), (336, 1000000000), (352, 1), (360, 650000000), (368, 1600000000), (392, 59000000),
      (400, 2000000), (440, 1001)]
    bob := ⟨program, 10000000, words 904 [(0, 5625366096), (8, 10), (40, 29)]⟩ }

theorem to_halted : Leads (climbed 1026 1024 1623917) (priceMetas .one) [priceKey] (priceData 1650000)
    (climbed 1026 (UInt64.toNat 1026) 1650000) := by climbs

theorem goes_halted : Goes dep nothingYet halted := goes_eighth.leads to_halted

/-! ### Bob is broke -/

def emptiedMoves : List Move := [⟨market, halted.market, emptied.market⟩, ⟨bob, halted.bob, emptied.bob⟩]

theorem emptied_words : (Settling.walk .close).eval (seenBy .close halted .two) halted.slot = .ok [
    (market, [(360, 650000000), (368, 1600000000), (376, 0), (384, 0), (0, 1407374884900981581), (456, 0), (392, 59000000),
      (352, 1), (328, 0), (344, 0), (320, 0)]),
    (bob, [(192, 0), (200, 0), (208, 0), (216, 0), (224, 0), (136, 0), (144, 0), (152, 0), (160, 0), (168, 0),
      (176, 0), (184, 0), (192, 0), (200, 0), (208, 0), (216, 0), (224, 0),
      (0, 5625366096), (104, 0), (112, 0), (120, 0), (128, 0)])] :=
  (settle_pieces .close halted .two (cash := 109000000) (s := ⟨109000000, 150000000, 0, 1026⟩)
    (s' := ⟨109000000, 150000000, 0, 1026⟩) (g := ⟨0, 150000000, 1, 1026⟩)
    (av := [(360, 650000000), (368, 1600000000), (376, 0), (384, 0), (0, 1407374884900981581), (456, 0), (392, 59000000),
      (352, 1), (328, 0), (344, 0), (320, 0)])
    (rv := [(56, 0), (64, 0), (72, 0), (80, 0), (88, 0), (0, 0), (8, 0), (16, 0), (24, 0), (32, 0), (40, 0), (48, 0),
      (56, 0), (64, 0), (72, 0), (80, 0), (88, 0)])
    (sums := [0, 0, 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem emptied_computed : settleOut .close halted .two =
    some (emptiedMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ emptied_words]
  decide +kernel

theorem to_emptied : Leads halted (refreshMetas .two) [] (settleData .close) emptied := by
  have p := put_bobFresh halted emptied.bob emptied.market
  refine settle_step .close (small_climbed _ _ _) .two emptiedMoves emptied_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := halted) .two, rfl, rfl⟩⟩) rfl p.1 p.2

theorem goes_emptied : Goes dep nothingYet emptied := goes_halted.leads to_emptied

/-- **A history reaches a market without contracts in which units are left.** It is active, its price is young and its
bankruptcy buffer is not empty. -/
theorem noContractsLeft : Reached Percolator.Core.program dep (chain emptied) ∧ DexOf (chain emptied) program dex ∧
    MarketOf (chain emptied) program dex market ∧
    let m := marketAt (chain emptied) market
    m.status = STATUS_ACTIVE ∧ Young (chain emptied) m ∧ m.oiLong = 0 ∧ m.oiShort = 0 ∧
    m.rawBasisLong = 1000000000 ∧ m.rawBasisShort = 0 ∧ m.bankruptcyBuffer = 59000000 := by
  refine ⟨goes_emptied.reached, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DexOf
    decide +kernel
  · unfold MarketOf
    decide +kernel
  · decide +kernel
  · unfold Young
    decide +kernel
  all_goals decide +kernel

/-- `MarketOpensAgain` there, with Ann as the only holder: at most two unsigned calls reopen the market or wind it
down, and Ann's money falls by no more than `lossNow` and `lockAtRisk`. -/
theorem opensAgain : ∃ calls c', calls ≤ 2 ∧ Exit.Unsigned dep.progId (chain emptied) calls c' ∧
    (Exit.Reopened c' market ∨ Exit.WindsDown c' market) ∧
    Headline.money (chain emptied) ann ≤ Headline.money c' ann + Exit.lossNow (chain emptied) ann +
      Exit.lockAtRisk (chain emptied) ann := by
  have small : Small emptied := small_of (by decide +kernel)
  have vaultIs : (dexAt (chain emptied) dex).vaultPda = vault := by decide +kernel
  obtain ⟨_, there, is, status, young, long, short, -, -, -⟩ := noContractsLeft
  have holders : Exit.UnitHolders (chain emptied) program dex market [ann] := by
    refine ⟨by decide +kernel, fun p member => ?_, fun p isP held => ?_⟩
    · obtain rfl := List.mem_singleton.mp member
      unfold PortfolioOf
      decide +kernel
    · obtain ⟨who, rfl⟩ := who_of (w := emptied) (by unfold OnlyThree; decide +kernel) isP
      revert held
      cases who <;> decide +kernel
  obtain ⟨calls, c', few, unsigned, end_, money⟩ := DeadSideEnds.marketOpensAgain dep (chain emptied) dex market [ann]
    goes_emptied.reached there (vaultIs ▸ onlyItSigns.1) (by rw [vaultIs]; decide +kernel)
    (fun k => Nat.le_trans (size_le small k) (by decide)) is ⟨status, long, short⟩ young holders
    (fun p member => by
      obtain rfl := List.mem_singleton.mp member
      unfold Exit.OthersAreYoung Young
      decide +kernel)
  exact ⟨calls, c', few, unsigned, end_, money ann (List.mem_singleton_self _)⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
