/-! Lane lean-risk-rootcause (15 Dec 2026): Nat facts over Toly's Core d8dee78 formulas. No imports (core Lean only).
  * `legCloseCap rawB oi raw = rawB * oi / raw` when `oi < raw` (K:246-249).
  * On an ACTIVE side with `adl ≥ ADL_MIN`, Toly proves `raw ≤ 1000 * oi` (Verify/TypedAdlSafety.lean:49). -/

/-- (ADL floor) If `raw ≤ 1000 * oi` then every leg's close cap is at least `⌊rawB / 1000⌋`.
    So no ADL on an ACTIVE market can leave a leg with `rawB ≥ 1000 * k` below close cap `k`. -/
theorem cap_ge_raw_div_1000 (rawB oi raw : Nat) (hraw : 0 < raw) (hfloor : raw ≤ 1000 * oi) :
    rawB / 1000 ≤ rawB * oi / raw := by
  apply (Nat.le_div_iff_mul_le hraw).mpr
  calc rawB / 1000 * raw ≤ rawB / 1000 * (1000 * oi) := Nat.mul_le_mul_left _ hfloor
    _ = rawB / 1000 * 1000 * oi := by rw [Nat.mul_assoc]
    _ ≤ rawB * oi := Nat.mul_le_mul_right _ (Nat.div_mul_le_self rawB 1000)

/-- Corollary used for reserve sizing: `rawB ≥ 1000 * k` ⇒ cap ≥ k. -/
theorem cap_ge_of_raw_ge (rawB oi raw k : Nat) (hraw : 0 < raw) (hfloor : raw ≤ 1000 * oi)
    (hk : 1000 * k ≤ rawB) : k ≤ rawB * oi / raw := by
  have h1 : k ≤ rawB / 1000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hk)
  exact Nat.le_trans h1 (cap_ge_raw_div_1000 rawB oi raw hraw hfloor)

/-- (one atom costs at most 1000 raw) Moving 1 effective atom off a side at the ADL floor burns
    `⌈raw / oi⌉ ≤ 1000` raw (proportionalRawRedU64, K:514-520). -/
theorem one_atom_raw_le_1000 (oi raw : Nat) (hoi : 0 < oi) (hfloor : raw ≤ 1000 * oi) :
    (raw + oi - 1) / oi ≤ 1000 := by
  have h : (raw + oi - 1) / oi < 1001 := (Nat.div_lt_iff_lt_mul hoi).mpr (by omega)
  omega

/-- (dust removal keeps Core's side invariant) A leg is Core dust iff `d * oi < raw` (close cap 0).
    Removing its raw from the side without touching `oi` keeps `oi ≤ raw'`: `oi + d ≤ raw`.
    This is the soundness fact behind a ClearDust op (and a dust-snap in mode 1/2/3). -/
theorem dust_removal_keeps_oi_le_raw (d oi raw : Nat) (hd : 0 < d) (hoi : 0 < oi) (hdust : d * oi < raw) :
    oi + d ≤ raw := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, oi = b + 1 := ⟨oi - 1, by omega⟩
  have hexp : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  rw [hexp] at hdust
  have : 0 ≤ a * b := Nat.zero_le _
  omega

/-- A dust leg's true (sub-atom) share is below one atom: `d * oi / raw = 0`, i.e. clearing it forgives < 1 atom. -/
theorem dust_share_lt_one (d oi raw : Nat) (hdust : d * oi < raw) : d * oi / raw = 0 :=
  Nat.div_eq_of_lt hdust

#print axioms cap_ge_raw_div_1000
#print axioms cap_ge_of_raw_ge
#print axioms one_atom_raw_le_1000
#print axioms dust_removal_keeps_oi_le_raw
#print axioms dust_share_lt_one
