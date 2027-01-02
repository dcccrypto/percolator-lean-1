"""python3 v.py ID ROOT: apply variant ID to the tree ROOT. Every text must occur exactly as often as given."""
import sys, pathlib
M = "0xFFFFFFFFFFFFFFFF"
C = "Percolator/Core/Impl/"
V = {
 "a01": [(C+"Takeover.lean", "return if t.mmBps ≤ feeBps then most", "return if t.mmBps < 0 then most")],
 "a02": [(C+"Takeover.lean", "greatest 1 (greatest priced helps)", "greatest 0 (greatest priced helps)")],
 "a03": [(C+"TradeFill.lean", "Scalar.require (0 < o.qty)", "Scalar.require (0 ≤ o.qty)")],
 "a04": [(C+"TradeSides.lean", "units ≤ MAX_RAW", "units ≤ "+M)],
 "a05": [(C+"PortfolioWalk.lean", "s.b ≤ s.a ∧ s.b ≠ most", "s.b ≤ s.a ∧ s.b ≤ most"),
         (C+"Portfolio.lean", "w.debt ≤ w.free ∧ w.debt ≠ most", "w.debt ≤ w.free ∧ w.debt ≤ most")],
 "a06": [(C+"ClearPosition.lean", "let totalLocked ← checkedSub s.totalLocked s.locked", "let totalLocked ← Scalar.pure (s.totalLocked - s.locked)"),
         (C+"ClearPosition.lean", "let totalMm ← checkedSub s.totalMm s.mm", "let totalMm ← Scalar.pure (s.totalMm - s.mm)"),
         (C+"ClearPosition.lean", "let totalIm ← checkedSub s.totalIm s.im", "let totalIm ← Scalar.pure (s.totalIm - s.im)"),
         (C+"ClearPosition.lean", "let activeLegs ← checkedSub s.activeLegs 1", "let activeLegs ← Scalar.pure (s.activeLegs - 1)")],
 "a07": [("Percolator/PropAmm/Impl/Quote.lean", "(itemAt ix k).mark ≤ MAX_PRICE then", "(itemAt ix k).mark ≤ "+M+" then"),
         ("Percolator/PropAmm/QuoteStep.lean", "SolanaM.require (mark <= MAX_PRICE) PErr", "SolanaM.require (mark <= "+M+") PErr")],
 "a08": [("Percolator/PropAmm/Impl/Handlers.lean", "Query.check (halfSpread <= BPS_DEN && maxFill > 0) PErr", "Query.check (halfSpread <= "+M+" && maxFill > 0) PErr")],
 "a09": [("Percolator/Oracle/Impl/AdapterCrankPlan.lean", "lim.maxConf <= BPS_DEN", "lim.maxConf <= "+M)],
 "a10": [(C+"Takeover.lean", "  contractsFor t.mark value\n\n/-- **The smallest", "  contractsFor t.mark (← checkedAdd value value)\n\n/-- **The smallest")],
 "a11": [(C+"Takeover.lean", "then 6 else 6 + 2", "then 1000006 else 1000006 + 2")],
 "a12": [(C+"Takeover.lean", "greatest 1 (greatest priced helps)", "greatest 1 helps")],
 "a13": [(C+"CreateMarket.lean", "t.mmBps <= t.imBps && t.liqFeeBps", "t.mmBps <= "+M+" && t.liqFeeBps")],
 "a14": [(C+"CreateMarket.lean", "t.liqFeeBps <= t.mmBps) PErr", "t.liqFeeBps <= "+M+") PErr")],
 "a15": [(C+"WithdrawCollateral.lean", "v.amount <= v.free", "v.amount <= "+M)],
 "a16": [(C+"PotPayout.lean", "v.amount <= v.held", "v.amount <= "+M)],
 "a17": [("Percolator/Layout.lean", "10_000_000_000_000     --", "20_000_000_000_000     --"),
         ("Percolator/Layout.lean", "100_000_000_000_000_000 --", "200_000_000_000_000_000 --"),
         ("Percolator/Layout.lean", "10_000_000_000_000_000 --", "20_000_000_000_000_000 --")],
 "a18": [("Percolator/Layout.lean", ":= 1_512_000 ", ":= 3_024_000 ")],
 "a19": [("Percolator/Layout.lean", ":= 1_000         -- hard", ":= 2_000         -- hard")],
 "a20": [("Percolator/Oracle/Impl/Formats.lean", ":= 9_000", ":= 18_000"),
         ("Percolator/Oracle/Impl/Ewma.lean", ":= 10_000_000 --", ":= 20_000_000 --")],
 "c01": [(C+"TradeWithMatcher.lean", "Query.check (← Query.signer 2) Err", "Query.check ((← Query.signer 2) || true) Err")],
 "c02": [(C+"WithdrawCollateral.lean", "Query.check (← same (Portfolio.q.owner pfl) (.account owner))", "Query.check ((← same (Portfolio.q.owner pfl) (.account owner)) || true)")],
 "c03": [(C+"Resolve.lean", "v.since < slot", "v.since ≤ "+M)],
 "c04": [("Percolator/Reward/Impl/SettleEpoch.lean", "slot ≥ a.endSlot", "slot ≥ 0")],
 "c05": [("Percolator/BufferPools/Impl/Withdraw.lean", "a.shares <= a.held", "a.shares <= "+M)],
 "w01": [(C+"WithdrawCollateral.lean", "all >= v.margin", "all >= v.margin / 2")],
 "w02": [(C+"PotPayout.lean", "need <= rest", "need / 2 <= rest")],
 "w03": [(C+"PotPayout.lean", "Settle.least v.backing.owed before <= after", "Settle.least v.backing.owed before / 2 <= after")],
 "w04": [(C+"Takeover.lean", "mulDivFloor mm 3 5", "mulDivFloor mm 4 5")],
 "w05": [(C+"NewPrice.lean", "diff <= budget", "diff / 2 <= budget")],
 "w06": [(C+"TradeFill.lean", "contracts ≤ t.maxContracts", "contracts / 2 ≤ t.maxContracts")],
 "w07": [(C+"TradeWithMatcher.lean", "size ≤ had)", "size / 2 ≤ had)")],
 "w08": [(C+"StartWindDown.lean", "v.maxAge < slot - v.last", "v.maxAge ≤ slot - v.last")],
 "w09": [("Percolator/Governance/Impl/Layout.lean", "yes > maxU64 snapshot live / 2\n\n", "yes ≥ maxU64 snapshot live / 2\n\n")],
 "w10": [(C+"TradeFill.lean", "excess p.allIm money ≤ credit", "excess p.allIm money / 2 ≤ credit")],
}
# round 2, only for 2c18d442
V.update({
 "n1": [(C+"Takeover.lean", "still ≤ need - qty)", "still ≤ "+M+")")],
 "n2": [(C+"TradeFill.lean", "(m.long.factor != 0 && m.short.factor != 0))", "(m.long.factor >= 0 && m.short.factor >= 0))")],
 "n3": [(C+"Settle.lean", "bpsFloor (excess all t.newMoney) t.lendBps", "bpsFloor (excess all 0) t.lendBps")],
 "n4": [(C+"ClearPosition.lean", "s.windsDown || held == 0", "s.windsDown || held ≤ "+M)],
 "n5": [(C+"CreateMarket.lean", "t.mmBps + t.maxMoveBps + bpsUp (t.mmBps * t.maxMoveBps) <= t.imBps", "t.mmBps + t.maxMoveBps + 0 * bpsUp (t.mmBps * t.maxMoveBps) <= t.imBps")],
 "n6": [("Percolator/Oracle/Impl/Ewma.lean", "def MAX_STOOD : UInt64 := 1_000_000_000_000_000_000", "def MAX_STOOD : UInt64 := 1_000_000")],
})
# a11r: a thousand dollars more, and the proof script that spells the number out follows (no page is touched)
H = "Percolator/Core/Proofs/TakeoverHelps.lean"
V["a11r"] = [(C+"Takeover.lean", "then 6 else 6 + 2", "then 1000000006 else 1000000006 + 2"),
 (H, ": Nat := 6 + if cut", ": Nat := 1000000006 + if cut"),
 (H, "show (6 : UInt64).toNat = 6 from rfl", "show (1000000006 : UInt64).toNat = 1000000006 from rfl")]
# after round 1: one cap alone, and the funding cap as large as its 16 bits allow
V["a20s"] = [("Percolator/Oracle/Impl/Formats.lean", ":= 9_000", ":= 18_000")]
V["a19m"] = [("Percolator/Layout.lean", ":= 1_000         -- hard", ":= 65_535        -- hard")]
if __name__ == "__main__":
    root = pathlib.Path(sys.argv[2])
    for f, old, new in V[sys.argv[1]]:
        s = (root/f).read_text()
        n = s.count(old)
        if n != 1: sys.exit(f"{sys.argv[1]} {f}: {n} times: {old!r}")
        (root/f).write_text(s.replace(old, new))
