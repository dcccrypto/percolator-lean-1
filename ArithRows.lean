import Percolator.Core.Impl.Portfolio
import Percolator.Core.Impl.TradeSides
import Percolator.Core.Impl.TradeFill
import Percolator.Core.Impl.NewPrice
/-! Reads rows `kind inputs answers` and compares the answers with the functions of Core. -/
open LeanSVM.Verify.Query Percolator.Core.Impl

def run {α : Type} (v : Scalar α) (f : α → List UInt64) : List UInt64 :=
  match v.eval with
  | .ok x => f x
  | .error e => [0xEEEE, e]

def b2u (b : Bool) : UInt64 := if b then 1 else 0

def answer : String → List UInt64 → Option (List UInt64 × List UInt64)
  | "settle", [k, pool, owed, lock, units, entry, unpaid, a, b, c, d, e] =>
    some (run (Settle.settle k ⟨pool, 0, owed, 0⟩ ⟨lock, units, entry, unpaid, 0, 0⟩)
      (fun (p, x, debt) => [p.cash, p.owed, x.cash, x.unpaid, debt]), [a, b, c, d, e])
  | "margin", [price, c, r, units, bps, least, w] =>
    let s : Settle.Side := ⟨0, c, r⟩
    some (run (do
      let n ← Settle.contractsOf s units
      Settle.marginFor ⟨price, bps, bps, least, 0, true⟩ s units n bps) (fun x => [x]), [w])
  | "worth", [c, r, units, w] => some (run (TradeFill.worth ⟨0, c, r⟩ units) (fun x => [x]), [w])
  | "move", [c, r, had, held, removes, adds, w1, w2, w3, w4] =>
    some (run (TradeSides.move ⟨0, c, r⟩ had held removes adds)
      (fun (s, taken, added) => [s.contracts, s.units, taken, added]), [w1, w2, w3, w4])
  | "close", [c, r, units, other, buffer, debt, w1, w2, w3, w4, w5, w6] =>
    some (run (Portfolio.close ⟨⟨1, 2000, 1000, 1, 0, true⟩, ⟨0, c, r⟩, ⟨0, 0, 0, 0⟩, ⟨c, other, buffer, 5, true⟩,
        ⟨0, units, 0, 0, 0, 0⟩, debt⟩)
      (fun q => [b2u q.terms.active, q.side.contracts, q.side.units, q.rest.contracts, q.rest.bankruptcyBuffer, q.pool.cash]),
      [w1, w2, w3, w4, w5, w6])
  | "index", [wins, step, oi, raw, k, rem, w1, w2] =>
    some (run (NewPrice.side (wins == 1) step oi raw k rem) (fun (a, b) => [a, b]), [w1, w2])
  | _, _ => none

def main (args : List String) : IO UInt32 := do
  let lines ← IO.FS.lines (args.headD "rows.txt")
  let mut same := 0
  let mut off := 0
  for l in lines do
    match l.splitOn " " with
    | kind :: rest =>
      match answer kind (rest.map fun s => UInt64.ofNat s.toNat!) with
      | some (got, want) =>
        if got == want then same := same + 1
        else
          off := off + 1
          if off ≤ 40 then IO.println s!"OFF {l} GOT {got}"
      | none => off := off + 1; IO.println s!"UNREAD {l}"
    | [] => pure ()
  IO.println s!"rows {lines.size} same {same} off {off}"
  return if off == 0 && lines.size > 17000 then 0 else 1
