import LeanSVM.Compiler.DataLenBoundsIxTest
set_option autoImplicit false
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds.IxTests (emptyLayout ixInput)
/-! ### A run that reaches a hash -/

/-- `ix_len >= 1`, then a table with the first `n` bytes of `ix` and a hash of it, with the digest in the frame. -/
def tableStmts (n : Int32) : List Stmt :=
  [.alloc 4 16, .store .b8 4 0 1, .storeImm .b8 4 8 n, .constImm 5 1, .stackAddr 6 (-32)]

def ixHashProg (n : Int32) : Program where
  entry := {
    name := "ix_hash_handler"
    params := #[0, 1]
    blocks := #[
      { id := 0, stmts := #[.load .b8 2 1 (-8)], term := .brCmpImm .ult 2 1 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 3 1], term := .ret 3 },
      { id := 2, stmts := (tableStmts n ++ [Stmt.syscall (some 14) "sol_sha256" #[4, 5, 6]]).toArray, term := .ret 5 }
    ]
  }
  rodata := ByteArray.empty

/-- Run statements that only touch registers and memory. -/
def runPlain : List Stmt → IRState → Option IRState
  | [], st => some st
  | s :: ss, st => if isPlainStmt s = true then (evalIRStmt s st).bind (runPlain ss) else none

theorem segs_of_runPlain {p : Program} : ∀ (ss : List Stmt) {c : IRCursor} {rest : List Stmt} {st' : IRState},
    c.stmts = ss ++ rest → runPlain ss c.st = some st' → IRSegs p c { c with stmts := rest, st := st' }
  | [], c, rest, st', hs, h => by
    obtain rfl : c.st = st' := Option.some.inj h
    obtain rfl : c.stmts = rest := hs
    exact .refl _
  | s :: ss, c, rest, st', hs, h => by
    simp only [runPlain] at h
    split at h
    · rename_i hp
      obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      exact .step (.plain (rest := ss ++ rest) hs hp h1)
        (segs_of_runPlain ss (c := { c with stmts := ss ++ rest, st := st1 }) rfl h2)
    · cases h

theorem runPlain_getD {ss : List Stmt} {st : IRState} (h : (runPlain ss st).isSome = true) :
    runPlain ss st = some ((runPlain ss st).getD st) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  simp only [hx, Option.getD_some]

def hashStart : IRCursor := initCursorIx (ixHashProg 1) ixInput emptyLayout.ixBase (ixHashProg 1).entry.blocks[0]!

def guardState : IRState := (runPlain [.load .b8 2 1 (-8)] hashStart.st).getD hashStart.st

def tableState : IRState := (runPlain (tableStmts 1) guardState).getD guardState

example : True := by
  let c1 : IRCursor := { hashStart with stmts := [], st := guardState }
  have hS1 : IRSegs (ixHashProg 1) hashStart c1 :=
    segs_of_runPlain [.load .b8 2 1 (-8)] rfl (runPlain_getD (by decide +kernel))
  let c2 : IRCursor := { c1 with
    bid := 2, stmts := tableStmts 1 ++ [.syscall (some 14) "sol_sha256" #[4, 5, 6]] }
  have hJ : IRStep (ixHashProg 1) c1 c2 := by
    have hLen : guardState.vregs 2 = 1 := by decide +kernel
    have hTerm : evalIRTerm ((ixHashProg 1).entry.blocks[0]!).term c1.st = .jump 2 #[] := by
      change evalIRTerm (.brCmpImm .ult 2 1 1 #[] 2 #[]) guardState = .jump 2 #[]
      simp only [evalIRTerm, hLen]
      exact if_neg (by decide)
    have hB0 : findBlock? c1.func.blocks.toList 0 = some (ixHashProg 1).entry.blocks[0]! := rfl
    have hB2 : findBlock? c1.func.blocks.toList 2 = some (ixHashProg 1).entry.blocks[2]! := rfl
    exact .jump rfl hB0 hTerm hB2 rfl
  let c3 : IRCursor := { c2 with stmts := [.syscall (some 14) "sol_sha256" #[4, 5, 6]], st := tableState }
  have hS2 : IRSegs (ixHashProg 1) c2 c3 :=
    segs_of_runPlain (tableStmts 1) rfl (runPlain_getD (by decide +kernel))
  have hReach : IRReachWithCalls (ixHashProg 1) hashStart c3 :=
    irReachWithCalls_of_irSegs (hS1.trans (.step hJ hS2))
  trivial
