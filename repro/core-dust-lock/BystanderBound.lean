/-! Lane toly-dustlock-verify (15 Dec 2026): bystander bound for proposed F1 (ClearDust on a cap-0 leg of an ACTIVE side, oi kept, raw := raw - d).
  Toly's PROOFS.md:316/INVARIANTS.md:248 give "inflate adl and healthy bystanders' effQty/MM" as the reason Core refuses to delete cap-0 legs.
  Core's margin eff is `effQtyCeil rawB oi raw = ceil(rawB*oi/raw)` (K:238-241). With dust d (d*oi < raw) cleared and another leg rawB (rawB + d <= raw):
  its eff grows by at most 1 atom per cleared leg.  No imports (core Lean only). -/

/-- Real-inequality core: x/m < x/raw + 1 in cross-multiplied Nat form, then ceiling. -/
theorem ceil_bump_le_one (x raw d : Nat) (hd : 0 < d) (hdr : d < raw)
    (hx : x * d < (raw - d) * raw) :
    (x + (raw - d) - 1) / (raw - d) ≤ (x + raw - 1) / raw + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, raw = m + d := ⟨raw - d, by omega⟩
  have hmpos : 0 < m := by omega
  have hrpos : 0 < raw := by omega
  have hmeq : raw - d = m := by omega
  rw [hmeq] at hx ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = (x + raw - 1) / raw := ⟨_, rfl⟩
  rw [← hq]
  -- x ≤ q * raw  (ceiling upper bound)
  have hxq : x ≤ q * raw := by
    have h1 := Nat.div_add_mod (x + raw - 1) raw
    have h2 := Nat.mod_lt (x + raw - 1) hrpos
    rw [← hq] at h1
    -- raw * q + r = x + raw - 1, r < raw
    have : x + raw - 1 = raw * q + (x + raw - 1) % raw := h1.symm
    rw [Nat.mul_comm] at this
    omega
  -- x < (q+1) * m
  have hlt : x < (q + 1) * m := by
    refine Nat.lt_of_not_le (fun hge => ?_)
    have a1 : (q + 1) * m * raw ≤ x * raw := Nat.mul_le_mul_right raw hge
    have a2 : x * m ≤ q * raw * m := Nat.mul_le_mul_right m hxq
    have a3 : x * raw = x * m + x * d := by rw [hm]; rw [Nat.mul_add]
    have a4 : x * d < m * raw := hx
    have a5 : (q + 1) * m * raw = q * raw * m + m * raw := by
      simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
    omega
  -- ceil bound: x + m - 1 < (q+2) * m
  have h3 : (q + 1 + 1) * m = (q + 1) * m + m := by rw [Nat.add_mul (q+1) 1 m, Nat.one_mul]
  have := (Nat.div_lt_iff_lt_mul hmpos).mpr (show x + m - 1 < (q + 1 + 1) * m by omega)
  omega

/-- Bystander leg `rawB` (another leg on the same side, rawB + d ≤ raw): after clearing a cap-0 leg of raw `d` (d*oi < raw),
    its margin eff `ceil(rawB*oi/(raw-d))` is at most 1 atom above the old `ceil(rawB*oi/raw)`. -/
theorem bystander_eff_bump_le_one (rawB oi raw d : Nat) (hd : 0 < d) (hoi : 0 < oi)
    (hdust : d * oi < raw) (hby : rawB + d ≤ raw) :
    (rawB * oi + (raw - d) - 1) / (raw - d) ≤ (rawB * oi + raw - 1) / raw + 1 := by
  have hdr : d < raw := by
    have : d ≤ d * oi := Nat.le_mul_of_pos_right d hoi
    omega
  apply ceil_bump_le_one _ raw d hd hdr
  -- rawB*oi*d ≤ (raw-d)*(oi*d) < (raw-d)*raw
  have hm : 0 < raw - d := by omega
  have h1 : rawB ≤ raw - d := by omega
  calc rawB * oi * d = rawB * (oi * d) := Nat.mul_assoc _ _ _
    _ ≤ (raw - d) * (oi * d) := Nat.mul_le_mul_right _ h1
    _ < (raw - d) * raw := Nat.mul_lt_mul_of_pos_left (by rw [Nat.mul_comm]; exact hdust) hm

#print axioms ceil_bump_le_one
#print axioms bystander_eff_bump_le_one
