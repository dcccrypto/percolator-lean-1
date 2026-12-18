def g (r : IO.Ref Nat) : IO Nat := do r.modify (·+1); r.get
def f (r : IO.Ref Nat) (n : Nat) : IO Nat := do
  if n >= 1 && (← g r) > 5 then pure 1 else pure 0
def main : IO Unit := do let r ← IO.mkRef 0; let _ ← f r 0; IO.println s!"g ran {← r.get} time(s) for n = 0"
#eval main
