import Percolator.Matchers.Proofs.PropAmmQuote
import Percolator.Matchers.Proofs.PropAmmSetup
import Percolator.Oracles.Proofs.AdapterRead

/-! # Proofs of the PropAMM's promises: `Note` -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBranch Percolator Percolator.PropAmm Percolator.PropAmm.Audit
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open Percolator.Declared
open LeanSVM.Verify.Handler (ClockNow getClockNow)
open Percolator.Oracle (Now freshAt)
open Percolator.OracleAdapter (FLAG_HAS_QUOTE FLAG_HYBRID_AH usesUnixTime)

namespace Percolator.PropAmm.Steps

/-- The place in the list that the instruction names. -/
abbrev indexOf (x : Inputs (Fin 2)) : Nat := (byteArrayRead x.ix 1).toNat

/-- What the adapter holds at byte `off`. -/
abbrev held (x : Inputs (Fin 2)) (off : UInt64) : UInt64 := byteArrayReadU64 (x.acct 1).data off.toNat

/-- Whether the adapter's base feed counts age in Unix seconds (Pyth or Chainlink). -/
abbrev pythOf (x : Inputs (Fin 2)) : Bool :=
  usesUnixTime (byteArrayRead (x.acct 1).data Oracle.Rec.Adapter.feedTypeOff.toNat)

/-- What the read gives. -/
def notingOf (x : Inputs (Fin 2)) : Noting :=
  ⟨(byteArrayRead x.ix 1).toUInt64, held x Oracle.Rec.Adapter.basePriceOff, held x Oracle.Rec.Adapter.baseTimeOff,
    if pythOf x then 1 else 0⟩

/-- The checks of the read. -/
structure Noteable (at_ : Now) (x : Inputs (Fin 2)) : Prop where
  listed : indexOf x < (byteArrayRead (x.acct 0).data 201).toNat ∧ (byteArrayRead (x.acct 0).data 201).toNat ≤ 8
  adapter : x.key 1 = byteArrayReadPubkey (x.acct 0).data (328 + 32 * indexOf x)
  owner : (x.acct 1).owner = byteArrayReadPubkey (x.acct 0).data 296
  funded : (x.acct 1).lamports ≠ 0
  market : held x Oracle.Rec.Adapter.marketIdOff = byteArrayReadU64 (x.acct 0).data (208 + 8 * indexOf x)
  plain : byteArrayRead (x.acct 1).data Oracle.Rec.Adapter.flagsOff.toNat &&& (FLAG_HAS_QUOTE ||| FLAG_HYBRID_AH) = 0 ∧
    held x Oracle.Rec.Adapter.ewmaAlphaBpsOff = 0
  live : held x Oracle.Rec.Adapter.baseLiveOff ≠ 0
  price : 0 < held x Oracle.Rec.Adapter.basePriceOff ∧ held x Oracle.Rec.Adapter.basePriceOff ≤ MAX_PRICE
  conf : byteArrayReadU64 (x.acct 0).data 280 ≤ BPS_DEN ∧ held x Oracle.Rec.Adapter.baseConfOff ≤
    held x Oracle.Rec.Adapter.basePriceOff * byteArrayReadU64 (x.acct 0).data 280 / BPS_DEN
  young : freshAt (pythOf x) at_ (held x Oracle.Rec.Adapter.baseTimeOff) (byteArrayReadU64 (x.acct 0).data 272) = true
  forward : byteArrayReadU64 (x.acct 0).data (584 + 8 * indexOf x) = 0 ∨
    byteArrayReadU64 (x.acct 0).data (648 + 8 * indexOf x) ≤ held x Oracle.Rec.Adapter.baseTimeOff

/-- The program's addresses of place `i` of the three arrays, and of the two lists. -/
theorem place_address (base i : UInt64) (low : base.toNat ≤ 712) (small : i.toNat < 8) :
    (base + i * 8).toNat = base.toNat + 8 * i.toNat ∧ (i < 8 → (base + i * 32).toNat = base.toNat + 32 * i.toNat) := by
  refine ⟨?_, fun _ => ?_⟩ <;>
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow] <;> omega

theorem note_read (at_ : Now) (x : Inputs (Fin 2)) (v : Noting) :
    (noteHandler at_).read.eval x = .ok v ↔ Noteable at_ x ∧ v = notingOf x := by
  unfold noteHandler
  dsimp only
  query_ok [Query.argByteAt, Query.requireLamports, Context.q.allowedCount, Context.q.maxConfBps, Context.q.maxAge]
  have index : ((byteArrayRead x.ix 1).toUInt64).toNat = indexOf x := UInt8.toNat_toUInt64 _
  have counted : (((byteArrayRead x.ix 1).toUInt64 < (byteArrayRead (x.acct 0).data 201).toUInt64 ∧
        (byteArrayRead (x.acct 0).data 201).toUInt64 ≤ 8)) ↔
      indexOf x < (byteArrayRead (x.acct 0).data 201).toNat ∧ (byteArrayRead (x.acct 0).data 201).toNat ≤ 8 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, index, UInt8.toNat_toUInt64]
    exact Iff.rfl
  change ((((byteArrayRead x.ix 1).toUInt64 < (byteArrayRead (x.acct 0).data 201).toUInt64 ∧
        (byteArrayRead (x.acct 0).data 201).toUInt64 ≤ 8)) ∧
      x.key 1 = byteArrayReadPubkey (x.acct 0).data (328 + (byteArrayRead x.ix 1).toUInt64 * 32).toNat ∧
      (x.acct 1).owner = byteArrayReadPubkey (x.acct 0).data 296 ∧ (x.acct 1).lamports ≠ 0 ∧
      held x Oracle.Rec.Adapter.marketIdOff =
        byteArrayReadU64 (x.acct 0).data (208 + (byteArrayRead x.ix 1).toUInt64 * 8).toNat ∧
      (byteArrayRead (x.acct 1).data Oracle.Rec.Adapter.flagsOff.toNat &&& (FLAG_HAS_QUOTE ||| FLAG_HYBRID_AH) = 0 ∧
        held x Oracle.Rec.Adapter.ewmaAlphaBpsOff = 0) ∧
      ((held x Oracle.Rec.Adapter.baseLiveOff ≠ 0 ∧ 0 < held x Oracle.Rec.Adapter.basePriceOff) ∧
        held x Oracle.Rec.Adapter.basePriceOff ≤ MAX_PRICE) ∧
      byteArrayReadU64 (x.acct 0).data 280 ≤ BPS_DEN ∧
      held x Oracle.Rec.Adapter.baseConfOff ≤
        held x Oracle.Rec.Adapter.basePriceOff * byteArrayReadU64 (x.acct 0).data 280 / BPS_DEN ∧
      freshAt (pythOf x) at_ (held x Oracle.Rec.Adapter.baseTimeOff) (byteArrayReadU64 (x.acct 0).data 272) = true ∧
      (byteArrayReadU64 (x.acct 0).data (584 + (byteArrayRead x.ix 1).toUInt64 * 8).toNat = 0 ∨
        byteArrayReadU64 (x.acct 0).data (648 + (byteArrayRead x.ix 1).toUInt64 * 8).toNat ≤
          held x Oracle.Rec.Adapter.baseTimeOff) ∧
      { index := (byteArrayRead x.ix 1).toUInt64, price := held x Oracle.Rec.Adapter.basePriceOff,
        published := held x Oracle.Rec.Adapter.baseTimeOff,
        clock := if pythOf x then 1 else 0 } = v) ↔ Noteable at_ x ∧ v = notingOf x
  rw [counted]
  -- with a listed place, the program's addresses are the page's
  have addresses : indexOf x < 8 →
      (328 + (byteArrayRead x.ix 1).toUInt64 * 32).toNat = 328 + 32 * indexOf x ∧
      (208 + (byteArrayRead x.ix 1).toUInt64 * 8).toNat = 208 + 8 * indexOf x ∧
      (584 + (byteArrayRead x.ix 1).toUInt64 * 8).toNat = 584 + 8 * indexOf x ∧
      (648 + (byteArrayRead x.ix 1).toUInt64 * 8).toNat = 648 + 8 * indexOf x := by
    intro small
    rw [← index] at small ⊢
    exact ⟨(place_address 328 _ (by decide) small).2 (UInt64.lt_iff_toNat_lt.mpr small),
      (place_address 208 _ (by decide) small).1, (place_address 584 _ (by decide) small).1,
      (place_address 648 _ (by decide) small).1⟩
  constructor
  · rintro ⟨listed, key, owner, funded, market, plain, ⟨⟨live, positive⟩, most⟩, bps, conf, young, forward, is⟩
    obtain ⟨a, b, c, d⟩ := addresses (by omega)
    rw [a] at key
    rw [b] at market
    rw [c, d] at forward
    exact ⟨⟨listed, key, owner, funded, market, plain, live, ⟨positive, most⟩, ⟨bps, conf⟩, young, forward⟩, is.symm⟩
  · rintro ⟨⟨listed, key, owner, funded, market, plain, live, ⟨positive, most⟩, ⟨bps, conf⟩, young, forward⟩, is⟩
    obtain ⟨a, b, c, d⟩ := addresses (by omega)
    rw [a, b, c, d]
    exact ⟨listed, key, owner, funded, market, plain, ⟨⟨live, positive⟩, most⟩, bps, conf, young, forward, is.symm⟩

end Percolator.PropAmm.Steps

namespace Percolator.PropAmm.Proofs
open Percolator.PropAmm.Steps

theorem noteEntry_eq : noteEntry = Handler.entryTimed (fun now => noteHandler ⟨now.slot, now.unixTime⟩) getClockNow
    PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem note_row : ((3 : UInt8), CheckedDispatch.exactly 2
    (Handler.entryTimed (fun now => noteHandler ⟨now.slot, now.unixTime⟩) getClockNow
      PErr.aliasedAccounts)) ∈ rows := by
  rw [← noteEntry_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem note_exactly : Audit.Note.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table note_row h unique)

theorem noted_iff (at_ : Now) (r b : Noting) : ((noteHandler at_).compute r 0).eval = .ok b ↔ b = r := by
  change Except.ok r = Except.ok b ↔ _
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]⟩

/-- The writes of a note. -/
def noteWords (r : Noting) : Contract.Words :=
  [(584 + r.index * 8, r.price), (648 + r.index * 8, r.published), (712 + r.index * 8, r.clock)]

theorem note_words (at_ : Now) (a b : Noting) (slot : UInt64) :
    ((noteHandler at_).fields 0 a slot b).words = noteWords b := rfl

theorem note_places (r : Noting) (small : r.index.toNat < 8) :
    (584 + r.index * 8).toNat = 584 + 8 * r.index.toNat ∧ (648 + r.index * 8).toNat = 648 + 8 * r.index.toNat ∧
      (712 + r.index * 8).toNat = 712 + 8 * r.index.toNat :=
  ⟨(place_address 584 _ (by decide) small).1, (place_address 648 _ (by decide) small).1,
    (place_address 712 _ (by decide) small).1⟩

theorem note_safe (at_ : Now) : (noteHandler at_).toUpdateN.Safe := by
  refine (noteHandler at_).safe (tSpecs := fun _ => contextSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  obtain ⟨noteable, rfl⟩ := (note_read at_ x a).mp read
  have same : b = notingOf x := (Except.ok.inj computed).symm
  subst same
  change Contract.Fits 776 (noteWords (notingOf x))
  have small : (notingOf x).index.toNat < 8 := by
    have := noteable.listed
    change ((byteArrayRead x.ix 1).toUInt64).toNat < 8
    rw [UInt8.toNat_toUInt64]
    change indexOf x < 8
    omega
  obtain ⟨p, t, c⟩ := note_places _ small
  intro f member
  simp only [noteWords, List.mem_cons, List.not_mem_nil, or_false] at member
  change f.1.toNat + 8 ≤ 776
  rcases member with rfl | rfl | rfl <;> dsimp only <;> omega

theorem note_bounded (at_ : Now) : (noteHandler at_).toUpdateN.Bounded := by
  refine (noteHandler at_).bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [noteHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 776 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 464 by decide⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 776 := (sat _ (List.Mem.head _)).exactSize 776 rfl
    have size' : UInt64.ofNat (x.acct 1).data.size = 464 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 464 rfl
    have has : 2 ≤ x.ix.size := long
    have fit0 : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 776 → Query.Fits x 0 o w := by
      intro o w h
      unfold Query.Fits
      rw [size]
      exact h
    have fit1 : ∀ (o : UInt64) (w : Nat), o.toNat + w ≤ 464 → Query.Fits x 1 o w := by
      intro o w h
      unfold Query.Fits
      rw [size']
      exact h
    unfold noteHandler
    dsimp only
    refine bind_bounded _ _ x has fun byte _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.allowedCount size (by decide)) fun count _ => ?_
    refine bind_bounded _ _ x trivial fun _ listed => ?_
    have small : (byte.toUInt64).toNat < 8 := by
      have both := Query.check_ok.mp listed
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at both
      have one := UInt64.lt_iff_toNat_lt.mp both.1
      have two := UInt64.le_iff_toNat_le.mp both.2
      have eight : (8 : UInt64).toNat = 8 := rfl
      omega
    have address : ∀ base : UInt64, base.toNat ≤ 712 → (base + byte.toUInt64 * 8).toNat + 8 ≤ 776 := by
      intro base low
      rw [(place_address base _ low small).1]
      omega
    have key : (328 + byte.toUInt64 * 32).toNat + 32 ≤ 776 := by
      rw [(place_address 328 _ (by decide) small).2 (UInt64.lt_iff_toNat_lt.mpr small)]
      have : (328 : UInt64).toNat = 328 := rfl
      omega
    repeat' first
      | exact trivial
      | refine bind_bounded _ _ x (fit0 _ _ (address _ (by decide))) fun _ _ => ?_
      | refine bind_bounded _ _ x (fit0 _ _ (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x (fit1 _ _ (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x (Context.fits_q.maxConfBps size (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x (Context.fits_q.maxAge size (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x ⟨trivial, fit0 _ _ key⟩ fun _ _ => ?_
      | refine bind_bounded _ _ x ⟨trivial, fit0 _ _ (by decide)⟩ fun _ _ => ?_
      | refine bind_bounded _ _ x trivial fun _ _ => ?_
      | refine bind_bounded _ _ x ⟨trivial, fun _ _ => trivial⟩ fun _ _ => ?_
/-- What the two accounts have to be before the handler reads them. -/
theorem note_specs (d : Audit.Note) (at_ : Now) :
    (∀ p ∈ (noteHandler at_).specs, p.2.Sat d.inputs p.1) ↔
      (metaIsWritable d.metas (d.key 0) = true ∧ IsContext (d.c.acctOrEmpty (d.key 0)) d.pid) ∧
      (d.c.acctOrEmpty (d.key 1)).data.size = 464 ∧
        byteArrayReadU32 (d.c.acctOrEmpty (d.key 1)).data 0 = Oracle.Rec.Adapter.marker := by
  have one : contextSpec.Sat d.inputs (0 : Fin 2) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsContext (d.c.acctOrEmpty (d.key 0)) d.pid := by
    refine (d.sat_record 0 contextSpec rfl rfl rfl rfl (UInt64.le_refl _)).trans
      ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun s => ?_, h.2⟩⟩
    cases s
  have small : (d.c.acctOrEmpty (d.key 1)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[1]'d.enough) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have two : adapterSpec.Sat d.inputs (1 : Fin 2) ↔
      (d.c.acctOrEmpty (d.key 1)).data.size = 464 ∧
        byteArrayReadU32 (d.c.acctOrEmpty (d.key 1)).data 0 = Oracle.Rec.Adapter.marker := by
    constructor
    · intro sat
      have sized : UInt64.ofNat (d.c.acctOrEmpty (d.key 1)).data.size = 464 := sat.exactSize 464 rfl
      have low := congrArg UInt64.toNat sized
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at low
      exact ⟨low, sat.tag 0 _ rfl⟩
    · rintro ⟨size, tag⟩
      have sized : UInt64.ofNat (d.inputs.acct 1).data.size = 464 := by
        change UInt64.ofNat (d.c.acctOrEmpty (d.key 1)).data.size = 464
        rw [size]
        rfl
      refine ⟨fun w => ?_, fun s => ?_, trivial, fun _ => ?_, fun off v e => ?_, fun off v e => ?_, fun need => ?_,
        fun n e => ?_⟩
      · exact nomatch w
      · exact nomatch s
      · rw [sized]
        decide
      · exact nomatch e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact tag
      · exact nomatch need
      · obtain rfl := Option.some.inj e
        exact sized
  simp only [noteHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, one, two]

/-- The page's conditions are the program's. -/
theorem note_allowed (d : Audit.Note) (count : d.metas.length = 2) (distinct : d.Distinct) (long : 2 ≤ d.ix.size) :
    d.Allowed ↔ (∀ p ∈ (noteHandler ⟨d.c.slot, d.c.unixTimestamp⟩).specs, p.2.Sat d.inputs p.1) ∧
      Noteable ⟨d.c.slot, d.c.unixTimestamp⟩ d.inputs := by
  rw [note_specs]
  have confIs : byteArrayReadU64 d.context.old.data 280 = d.settings.maxConfBps := rfl
  have ageIs : byteArrayReadU64 d.context.old.data 272 = d.settings.maxAge := rfl
  have limit : d.price ≤ MAX_PRICE → d.settings.maxConfBps ≤ BPS_DEN →
      (d.adapter.before.baseConf ≤ d.price * d.settings.maxConfBps / BPS_DEN ↔
        d.adapter.before.baseConf.toNat ≤ d.price.toNat * d.settings.maxConfBps.toNat / BPS_DEN.toNat) := by
    intro most bps
    have price : d.price.toNat ≤ 1000000000000 := UInt64.le_iff_toNat_le.mp most
    have share : d.settings.maxConfBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp bps
    have product : d.price.toNat * d.settings.maxConfBps.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul price share) (by decide)
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt product]
  have young := Percolator.Oracles.Proofs.AdapterRead.young d.pyth ⟨d.c.slot, d.c.unixTimestamp⟩ d.settings.maxAge
    d.time
  constructor
  · intro a
    refine ⟨⟨a.context, a.adapter.2.2.2.1, a.adapter.2.2.2.2⟩, ?_⟩
    exact ⟨a.listed, a.adapter.1, a.adapter.2.2.1, a.adapter.2.1, a.market, a.plain, a.live, a.price,
      ⟨a.conf.1, (limit a.price.2 a.conf.1).mpr a.conf.2⟩, young.mpr a.young, a.forward⟩
  · rintro ⟨⟨context, size, tag⟩, n⟩
    exact ⟨⟨count, distinct⟩, long, context, n.listed, ⟨n.adapter, n.funded, n.owner, size, tag⟩, n.market, n.plain,
      n.live, n.price, ⟨n.conf.1, (limit n.price.2 n.conf.1).mp n.conf.2⟩, young.mp n.young, n.forward⟩

/-! ### What a note leaves in the context -/

theorem note_miss (r : Noting) (small : r.index.toNat < 8) (j w : Nat)
    (a : j + w ≤ 584 + 8 * r.index.toNat ∨ 592 + 8 * r.index.toNat ≤ j)
    (b : j + w ≤ 648 + 8 * r.index.toNat ∨ 656 + 8 * r.index.toNat ≤ j)
    (c : j + w ≤ 712 + 8 * r.index.toNat ∨ 720 + 8 * r.index.toNat ≤ j) : TypedRecord.Miss (noteWords r) j w := by
  obtain ⟨p, t, k⟩ := note_places r small
  intro word member
  simp only [noteWords, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> dsimp only <;> omega

/-- The three written words read back. -/
theorem note_reads (data : ByteArray) (size : data.size = 776) (r : Noting) (small : r.index.toNat < 8) :
    let new := applyWordsBytes data (noteWords r)
    byteArrayReadU64 new (584 + 8 * r.index.toNat) = r.price ∧
      byteArrayReadU64 new (648 + 8 * r.index.toNat) = r.published ∧
      byteArrayReadU64 new (712 + 8 * r.index.toNat) = r.clock := by
  intro new
  obtain ⟨p, t, k⟩ := note_places r small
  have one : ∀ (before : ByteArray) (off v : UInt64), before.size = 776 → off.toNat + 8 ≤ 776 →
      byteArrayReadU64 (applyWordsBytes before [(off, v)]) off.toNat = v := by
    intro before off v long fits
    exact TypedRecord.read64_in _ _ _ (by omega)
  have later : ∀ (before : ByteArray) (off : UInt64) (v : UInt64) (j : Nat),
      (j + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ j) →
      byteArrayReadU64 (applyWordsBytes before [(off, v)]) j = byteArrayReadU64 before j := by
    intro before off v j away
    refine TypedRecord.read64_miss _ _ _ (fun word member => ?_)
    rw [List.mem_singleton.mp member]
    exact away.symm
  have split : new = applyWordsBytes (applyWordsBytes (applyWordsBytes data [(584 + r.index * 8, r.price)])
      [(648 + r.index * 8, r.published)]) [(712 + r.index * 8, r.clock)] := by
    rw [← DslLifecycle.applyWordsBytes_append, ← DslLifecycle.applyWordsBytes_append]
    rfl
  have sized : ∀ (b : ByteArray) (w : Contract.Words), b.size = 776 → (applyWordsBytes b w).size = 776 :=
    fun b w h => (DslLifecycle.applyWordsBytes_size ..).trans h
  rw [split, ← p, ← t, ← k]
  refine ⟨?_, ?_, ?_⟩
  · rw [later _ _ _ _ (by omega), later _ _ _ _ (by omega)]
    exact one _ _ _ size (by omega)
  · rw [later _ _ _ _ (by omega)]
    exact one _ _ _ (sized _ _ size) (by omega)
  · exact one _ _ _ (sized _ _ (sized _ _ size)) (by omega)

/-- The settings end below byte 328. -/
theorem view_congr (a b : ByteArray) (byte : ∀ off, off < 328 → byteArrayRead a off = byteArrayRead b off)
    (four : ∀ off, off + 4 ≤ 328 → byteArrayReadU32 a off = byteArrayReadU32 b off)
    (eight : ∀ off, off + 8 ≤ 328 → byteArrayReadU64 a off = byteArrayReadU64 b off) : view a = view b := by
  unfold view Context.readBytesAt byteArrayReadPubkey
  simp (disch := decide) only [UInt64.reduceAdd, UInt64.reduceToNat, Nat.reduceAdd, byte, four, eight]

theorem note_both (d : Audit.Note) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  obtain ⟨two, ran⟩ := ran_timed d _ table note_row ok (by decide) unique
  have long : 2 ≤ d.ix.size :=
    long_of_ran (fun slot => noteHandler ⟨slot, d.c.unixTimestamp⟩) (note_safe _) (note_bounded _) d.fits ran
      (by decide)
  obtain ⟨count, distinct, specs, v, new, read, computed⟩ :=
    met_of_ran d (fun slot => noteHandler ⟨slot, d.c.unixTimestamp⟩) (note_safe _) (note_bounded _) two ran (by decide)
  obtain ⟨noteable, rfl⟩ := (note_read _ _ v).mp read
  have same := (noted_iff ⟨d.c.slot, d.c.unixTimestamp⟩ _ _).mp computed
  subst same
  have allowed : d.Allowed := (note_allowed d count distinct long).mpr ⟨specs, noteable⟩
  obtain ⟨_, v', new', _, -, read', computed', -, silent, wrote⟩ :=
    Handler.ran_quiet (fun slot => noteHandler ⟨slot, d.c.unixTimestamp⟩) (note_safe _) (note_bounded _)
      (fun _ _ _ _ => rfl) d.fits ran (by decide)
  have vv : v' = notingOf d.inputs := Except.ok.inj (read'.symm.trans read)
  subst vv
  have nn := (noted_iff ⟨d.c.slot, d.c.unixTimestamp⟩ _ _).mp computed'
  subst nn
  have listed' : (d.key 0, noteWords (notingOf d.inputs)) ∈
      List.ofFn fun i : Fin 1 => (d.key ((noteHandler ⟨d.c.slot, d.c.unixTimestamp⟩).targets i),
        ((noteHandler ⟨d.c.slot, d.c.unixTimestamp⟩).fields i (notingOf d.inputs) d.c.slot
          (notingOf d.inputs)).words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have record := allowed.context.2
  have live := record.1
  have data := d.newData ok wrote listed' (List.not_mem_nil) live (R := ByteArray) id
  have only := d.onlyData ok wrote listed' (List.not_mem_nil) live (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  refine ⟨allowed, ?_, only, others, silent⟩
  have size : d.context.old.data.size = 776 := record.2.2.1
  have bytes : d.context.new.data = applyWordsBytes d.context.old.data (noteWords (notingOf d.inputs)) :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  have index : (notingOf d.inputs).index.toNat = d.index := UInt8.toNat_toUInt64 _
  have small : (notingOf d.inputs).index.toNat < 8 := by
    have := allowed.listed
    omega
  obtain ⟨price, time, clock⟩ := note_reads d.context.old.data size _ small
  rw [index] at price time clock
  have away := note_miss (notingOf d.inputs) small
  rw [index] at away
  have eight : ∀ j, (j + 8 ≤ 584 + 8 * d.index ∨ 592 + 8 * d.index ≤ j) →
      (j + 8 ≤ 648 + 8 * d.index ∨ 656 + 8 * d.index ≤ j) → (j + 8 ≤ 712 + 8 * d.index ∨ 720 + 8 * d.index ≤ j) →
      byteArrayReadU64 (applyWordsBytes d.context.old.data (noteWords (notingOf d.inputs))) j =
        byteArrayReadU64 d.context.old.data j :=
    fun j a b c => TypedRecord.read64_miss _ _ _ (away j 8 a b c)
  have low : ∀ j, j + 8 ≤ 584 →
      byteArrayReadU64 (applyWordsBytes d.context.old.data (noteWords (notingOf d.inputs))) j =
        byteArrayReadU64 d.context.old.data j :=
    fun j h => eight j (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
  unfold Audit.Note.Effect
  dsimp only
  rw [bytes]
  refine ⟨price, time, clock, ?_, ?_, fun i hi => low _ (by omega), fun i hi => ⟨?_, fun ne => ?_⟩⟩
  · exact TypedRecord.read32_miss _ _ _ (away 0 4 (.inl (by omega)) (.inl (by omega)) (.inl (by omega)))
  · refine view_congr _ _ (fun off h => ?_) (fun off h => ?_) (fun off h => low off (by omega))
    · exact TypedRecord.read8_miss _ _ _ (away off 1 (.inl (by omega)) (.inl (by omega)) (.inl (by omega)))
    · exact TypedRecord.read32_miss _ _ _ (away off 4 (.inl (by omega)) (.inl (by omega)) (.inl (by omega)))
  · unfold adapterOf byteArrayReadPubkey
    rw [low _ (by omega), low _ (by omega), low _ (by omega), low _ (by omega)]
  · have : d.index < 8 := index ▸ small
    exact ⟨eight _ (by omega) (by omega) (by omega), eight _ (by omega) (by omega) (by omega),
      eight _ (by omega) (by omega) (by omega)⟩

theorem note_works (d : Audit.Note) (al : d.Allowed) : d.ok := by
  have count : d.metas.length = 2 := al.accounts.1
  have distinct := al.accounts.2
  obtain ⟨specs, noteable⟩ := (note_allowed d count distinct al.length).mp al
  exact meets_timed d _ table note_row (note_safe _) (note_bounded _) (fun _ _ _ => rfl) (fun _ m => nomatch m)
    al.length ⟨count, distinct, specs, notingOf d.inputs, notingOf d.inputs, (note_read _ _ _).mpr ⟨noteable, rfl⟩,
      (noted_iff ⟨d.c.slot, d.c.unixTimestamp⟩ _ _).mpr rfl⟩ (by decide) unique

theorem noteExactlyWhenAllowed : Audit.NoteExactlyWhenAllowed :=
  ⟨note_exactly, fun d => ⟨fun ok => (note_both d ok).1, note_works d⟩⟩

theorem noteEffect : Audit.NoteEffect := fun d ok => (note_both d ok).2

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."
