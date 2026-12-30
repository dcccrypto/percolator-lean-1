# plants.py: inject LSVM_PLANT into CertKernel.lean of the tree in cwd (same edit for before and after)
p = 'LeanSVM/Compiler/CertKernel.lean'
s = open(p).read()
def sub(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new, 1)
sub('(res : CertifiedCompileResult) (so : ByteArray) (jobs : Nat) :\n    Except String KernelModules := do',
    '(res : CertifiedCompileResult) (so : ByteArray) (jobs : Nat) (plant : String := "") :\n    Except String KernelModules := do')
sub('  let mods ← match renderKernelModules env modName targetMod entry res so jobs with',
    '  let plant := (← IO.getEnv "LSVM_PLANT").getD ""\n  let mods ← match renderKernelModules env modName targetMod entry res so jobs plant with')
# Items are numbered as after the change: side, then apart. With --jobs 8, item i is in module side(1+(i-1)%7).
code = r'''  let items := parts.side ++ parts.apart.map (·.2)
  let has (t pat : String) : Bool := (t.splitOn pat).length > 1
  let edit (sel : Nat → String → Bool) (f : String → String) (q : CertDump.CertParts) : CertDump.CertParts :=
    { q with side := q.side.zipIdx.map (fun (t, k) => if sel k t then f t else t),
             apart := q.apart.zipIdx.map (fun ((nm, t), k) => if sel (q.side.length + k) t then (nm, f t) else (nm, t)) }
  let at_ (i : Nat) (extra : String) := edit (fun k _ => k == i) (· ++ extra)
  let _ := items
  let helper := "\ntheorem plant_nb : ∀ p : Prop, p := by\n  intro p\n  sorry\n"
  let parts : CertDump.CertParts := match plant with
    -- a sorried helper in item 1, used in place of real proofs by later items of the same module
    | "side_neighbour" =>
      edit (fun k t => k > 1 && (k - 1) % 7 == 0 && has t "by decide +kernel")
        (·.replace "by decide +kernel" "by exact plant_nb _") (at_ 1 helper parts)
    -- the same, the helper in an item of `side` and used by the `apart` items of its module
    | "side_apart_neighbour" =>
      edit (fun k t => k ≥ parts.side.length && (k - 1) % 7 == 0 && has t "by decide +kernel")
        (·.replace "by decide +kernel" "by exact plant_nb _") (at_ 1 helper parts)
    | "false_in_middle" => at_ 8 "\ntheorem plant_false : (2 : _root_.Nat) + 2 = 5 := by decide +kernel\n" parts
    | "false_in_last" => at_ (items.length - 1) "\ntheorem plant_false : (2 : _root_.Nat) + 2 = 5 := by decide +kernel\n" parts
    | "clash_same_module" =>
      at_ 8 "\ntheorem plant_clash : (1 : _root_.Nat) = 1 := rfl\n" (at_ 1 "\ntheorem plant_clash : _root_.True := _root_.True.intro\n" parts)
    | "clash_two_modules" =>
      at_ 2 "\ntheorem plant_clash : (1 : _root_.Nat) = 1 := rfl\n" (at_ 1 "\ntheorem plant_clash : _root_.True := _root_.True.intro\n" parts)
    | "clash_with_real" => at_ (items.length - 1) "\ntheorem certHex : _root_.True := _root_.True.intro\n" parts
    | "late_neighbour" =>
      { parts with late := parts.late.map fun (n, nd, t) =>
          if n == "text" then (n, nd, t ++ helper)
          else if n == "elfForm" then (n, nd, t.replace "  decide +kernel\n" "  exact plant_nb _\n")
          else (n, nd, t) }
    -- a false theorem that nothing uses, proved by `sorry`: expected to pass before and after
    | "unused_sorry" => at_ 8 "\ntheorem plant_unused : _root_.False := by\n  sorry\n" parts
    | _ => parts
'''
anchor = '  let footer := s!"end {modName}\\n"'
sub(anchor, code + anchor)
open(p, 'w').write(s)
