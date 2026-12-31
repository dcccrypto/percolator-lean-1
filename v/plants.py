# plants.py: inject LSVM_PLANT into CertKernel.lean of the tree in cwd (same edit for every tree)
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
code = r'''  let has (t : String) : Bool := (t.splitOn "by decide +kernel").length > 1
  let helper := "theorem plant_nb : ∀ p : Prop, p := by\n  intro p\n  sorry\n\n"
  let poison (t : String) := helper ++ t.replace "by decide +kernel" "by exact plant_nb _"
  let onNth (i : Nat) (f : String → String) (l : List String) := l.zipIdx.map fun (t, k) => if k == i then f t else t
  let findAt (l : List String) := (l.findIdx? has).getD l.length
  let add (x : String) (t : String) := t ++ "\n" ++ x
  let bad := "theorem plant_false : (2 : _root_.Nat) + 2 = 5 := by decide +kernel\n"
  let stepTexts := parts.steps.map fun u => "\n".intercalate u.theorems
  if plant == "sorry_side" && findAt parts.side == parts.side.length then throw "PLANT NOT APPLIED"
  if plant == "sorry_chunk" && findAt parts.chunks == parts.chunks.length then throw "PLANT NOT APPLIED"
  if plant == "sorry_step" && findAt stepTexts == stepTexts.length then throw "PLANT NOT APPLIED"
  let parts : CertDump.CertParts := match plant with
    | "sorry_side" => { parts with side := onNth (findAt parts.side) poison parts.side }
    | "sorry_chunk" => { parts with chunks := onNth (findAt parts.chunks) poison parts.chunks }
    | "sorry_step" =>
      { parts with steps := parts.steps.zipIdx.map fun (u, k) =>
          if k == findAt stepTexts then
            { u with theorems := helper :: u.theorems.map (·.replace "by decide +kernel" "by exact plant_nb _") }
          else u }
    | "sorry_late" =>
      { parts with late := parts.late.map fun (n, nd, t) =>
          if n == "text" then (n, nd, t ++ "\n" ++ helper)
          else if n == "elfForm" then (n, nd, t.replace "  decide +kernel\n" "  exact plant_nb _\n")
          else (n, nd, t) }
    | "false_side" => { parts with side := onNth 1 (add bad) parts.side }
    | "false_chunk" => { parts with chunks := onNth 0 (add bad) parts.chunks }
    | "clash_two_modules" =>
      let inner := onNth 1 (add "theorem plant_clash : _root_.True := _root_.True.intro\n") parts.side
      let outer := onNth 2 (add "theorem plant_clash : (1 : _root_.Nat) = 1 := rfl\n") inner
      { parts with side := outer }
    | "clash_chunk_side" =>
      { parts with chunks := onNth 0 (add "theorem plant_clash : (1 : _root_.Nat) = 1 := rfl\n") parts.chunks,
                   side := onNth 1 (add "theorem plant_clash : _root_.True := _root_.True.intro\n") parts.side }
    | "clash_with_real" => { parts with side := onNth 1 (add "theorem certHex : _root_.True := _root_.True.intro\n") parts.side }
    | "dup_statement_one_sorried" =>
      let inner := onNth 1 (add "theorem plant_dup : (2 : _root_.Nat) = 2 := by\n  sorry\n") parts.side
      let outer := onNth 2 (add "theorem plant_dup : (2 : _root_.Nat) = 2 := rfl\n") inner
      { parts with side := outer }
    | "unused_sorry" => { parts with side := onNth 1 (add "theorem plant_unused : _root_.False := by\n  sorry\n") parts.side }
    | _ => parts
'''
anchor = '  let footer := s!"end {modName}\\n"'
sub(anchor, code + anchor)
open(p, 'w').write(s)
