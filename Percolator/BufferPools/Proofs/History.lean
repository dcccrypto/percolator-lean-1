import Percolator.BufferPools.Proofs.HistoryStep

/-! # Proofs of `BufferPools/Audit/BufferPoolsHistory.lean` -/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.History
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule Percolator.BufferPools.Audit
open Percolator.BufferPoolsModule.Rec (Pool Receipt)

variable {pid : Pubkey} {signers : List Pubkey} {c c' : Chain}

/-! ### What always holds -/

theorem sum_same {f g : Pubkey → Nat} (keys : List Pubkey) (each : ∀ k ∈ keys, f k = g k) :
    (keys.map f).sum = (keys.map g).sum := by
  rw [List.map_congr_left each]

/-- The sum over some keys is at most the value at `r` and the sum over the others. -/
theorem sum_split (f : Pubkey → Nat) (r : Pubkey) (keys : List Pubkey) :
    (keys.map f).sum ≤ f r + ((keys.filter (· ≠ r)).map f).sum ∨ ¬ keys.Nodup := by
  induction keys with
  | nil => exact .inl (Nat.zero_le _)
  | cons k rest ih =>
    by_cases distinct : (k :: rest).Nodup
    · refine .inl ?_
      obtain ⟨out, tail⟩ := List.nodup_cons.mp distinct
      have ih := ih.resolve_right fun no => no tail
      by_cases same : k = r
      · subst same
        have all : rest.filter (· ≠ k) = rest := List.filter_eq_self.mpr fun x listed => by
          simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
          exact fun eq => out (eq ▸ listed)
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
          List.map_cons, List.sum_cons]
        rw [show (rest.filter fun x => decide (¬ x = k)) = rest from all]
        exact Nat.le_refl _
      · simp only [List.filter_cons, ne_eq, same, not_false_eq_true, decide_true, ite_true, List.map_cons,
          List.sum_cons] at ih ⊢
        omega
    · exact .inr distinct

theorem sharesOf_look {p k : Pubkey} (same : at_ pid c' k = at_ pid c k) :
    sharesOf pid c' p k = sharesOf pid c p k := by
  unfold sharesOf
  rw [same]

theorem sharesOf_own {p r : Pubkey} (own : NoneOrOf p (at_ pid c r)) : sharesOf pid c p r = held (at_ pid c r) := by
  unfold sharesOf held
  rcases own with none_ | ⟨R, there, home⟩
  · rw [none_]
  · rw [there]
    exact ite_eq_left home

theorem sharesOf_other {p q r : Pubkey} (own : NoneOrOf p (at_ pid c r)) (other : q ≠ p) :
    sharesOf pid c q r = 0 := by
  unfold sharesOf
  rcases own with none_ | ⟨R, there, home⟩
  · rw [none_]
  · rw [there]
    exact ite_eq_right fun same => other (same.symm.trans home)

theorem Good.after (good : Good pid c) (change : Change pid signers c c') : Good pid c' := by
  cases change with
  | @newPool p P _ free now empty live rest _ =>
    have before {k : Pubkey} {r : Rec} (seen : at_ pid c' k = r) (other : k ≠ p) : at_ pid c k = r :=
      (rest k other).look.symm.trans seen
    refine ⟨fun k there => ?_, fun k R seen => ?_, fun q Q seen keys distinct => ?_⟩
    · by_cases here : k = p
      · exact here ▸ live
      · have was : at_ pid c k ≠ .none := fun none_ => there ((rest k here).2 none_)
        exact ((rest k here).1 was).live (good.live k was)
    · have other : k ≠ p := fun same => by
        subst same
        cases now.symm.trans seen
      obtain ⟨Q, pool, asked⟩ := good.home k R (before seen other)
      have apart : R.pool ≠ p := fun same => by
        rw [same, free] at pool
        cases pool
      exact ⟨Q, (rest _ apart).look.trans pool, asked⟩
    · by_cases here : q = p
      · subst here
        cases now.symm.trans seen
        refine .inr ⟨empty, ?_⟩
        rw [sum_same (g := fun _ => 0) keys fun k _ => ?_]
        · exact List.sum_eq_zero_iff_forall_eq_nat.mpr fun x listed =>
            (List.mem_map.mp listed).elim fun _ is => is.2.symm
        · unfold sharesOf
          split
          · next R there =>
            refine ite_eq_right fun home => ?_
            have other : k ≠ q := fun same => by
              subst same
              cases now.symm.trans there
            obtain ⟨Q, pool, -⟩ := good.home k R (before there other)
            rw [home, free] at pool
            cases pool
          · rfl
      · rw [sum_same (g := sharesOf pid c q) keys fun k _ => ?_]
        · exact good.covered q Q (before seen here) keys distinct
        · by_cases same : k = p
          · subst same
            unfold sharesOf
            rw [now, free]
          · exact sharesOf_look (rest k same).look
  | @receipt p r P total pool now old new signed asked follows live rest =>
    have apart : r ≠ p := fun same => by
      subst same
      rcases old with none_ | ⟨R, there, -⟩
      · cases pool.symm.trans none_
      · cases pool.symm.trans there
    refine ⟨fun k there => ?_, fun k R seen => ?_, fun q Q seen keys distinct => ?_⟩
    · by_cases isPool : k = p
      · exact isPool ▸ live.1
      by_cases isReceipt : k = r
      · subst isReceipt
        exact live.2 there
      have kept := rest k isPool isReceipt
      have was : at_ pid c k ≠ .none := fun none_ => there (kept.2 none_)
      exact (kept.1 was).live (good.live k was)
    · by_cases isReceipt : k = r
      · subst isReceipt
        rcases new with none_ | ⟨S, there, home⟩
        · cases none_.symm.trans seen
        · cases there.symm.trans seen
          exact ⟨{ P with totalShares := total }, home ▸ now, asked _ seen⟩
      have isPool : k ≠ p := fun same => by
        subst same
        cases now.symm.trans seen
      obtain ⟨Q, there, fine⟩ := good.home k R ((rest k isPool isReceipt).look.symm.trans seen)
      by_cases here : R.pool = p
      · rw [here, pool] at there
        cases there
        exact ⟨{ P with totalShares := total }, here ▸ now, fine⟩
      · have other : R.pool ≠ r := fun same => by
          rw [same] at there
          rcases old with none_ | ⟨S, seen, -⟩
          · cases none_.symm.trans there
          · cases seen.symm.trans there
        exact ⟨Q, (rest _ here other).look.trans there, fine⟩
    · by_cases here : q = p
      · subst here
        cases now.symm.trans seen
        have small := (sum_split (sharesOf pid c' q) r keys).resolve_right fun no => no distinct
        have before := good.covered q P pool (r :: keys.filter (· ≠ r))
          (List.nodup_cons.mpr ⟨by simp, distinct.filter _⟩)
        have others : ((keys.filter (· ≠ r)).map (sharesOf pid c' q)).sum =
            ((keys.filter (· ≠ r)).map (sharesOf pid c q)).sum := sum_same _ fun k listed => by
          have notReceipt : k ≠ r := by simpa using (List.mem_filter.mp listed).2
          by_cases isPool : k = q
          · subst isPool
            unfold sharesOf
            rw [now, pool]
          · exact sharesOf_look (rest k isPool notReceipt).look
        rw [List.map_cons, List.sum_cons, sharesOf_own old] at before
        rw [others, sharesOf_own new] at small
        change _ ≤ total.toNat ∨ total = 0 ∧ _
        rcases follows with ⟨zero, first⟩ | ⟨flow, grows⟩
        · have none_ : P.totalShares.toNat = 0 := congrArg UInt64.toNat zero
          omega
        · rcases before with some_ | ⟨zero, none_⟩
          · omega
          · have none' : P.totalShares.toNat = 0 := congrArg UInt64.toNat zero
            have fewer := grows zero
            refine .inr ⟨UInt64.toNat_inj.mp ?_, ?_⟩
            · change _ = 0
              omega
            · omega
      · have notReceipt : q ≠ r := fun same => by
          subst same
          rcases new with none_ | ⟨S, there, -⟩
          · cases none_.symm.trans seen
          · cases there.symm.trans seen
        rw [sum_same (g := sharesOf pid c q) keys fun k _ => ?_]
        · exact good.covered q Q ((rest q here notReceipt).look.symm.trans seen) keys distinct
        · by_cases isPool : k = p
          · subst isPool
            unfold sharesOf
            rw [now, pool]
          by_cases isReceipt : k = r
          · subst isReceipt
            rw [sharesOf_other new here, sharesOf_other old here]
          · exact sharesOf_look (rest k isPool isReceipt).look

/-- Nothing happened to the records. -/
theorem Good.quiet (good : Good pid c) (quiet : ∀ k, Kept pid c c' k) : Good pid c' := by
  have same : at_ pid c' = at_ pid c := funext fun k => (quiet k).look
  refine ⟨fun k there => ?_, fun k R seen => ?_, fun p P seen keys distinct => ?_⟩
  · rw [same] at there
    exact ((quiet k).1 there).live (good.live k there)
  · rw [same] at seen ⊢
    exact good.home k R seen
  · rw [same] at seen
    rw [sum_same (g := sharesOf pid c p) keys fun k _ => sharesOf_look (quiet k).look]
    exact good.covered p P seen keys distinct

/-! ### Other programs, and the end of a transaction -/

theorem other_quiet {dep : Deployment} {p : Pubkey} (notSystem : dep.progId ≠ systemProgId)
    (step : EntryStep dep c (.other p) c') (k : Pubkey) : Kept dep.progId c c' k := by
  cases step with
  | other notOurs rules _ =>
    by_cases mine : (c.acctOrEmpty k).owner = dep.progId
    · cases had : c.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, had] at mine
        exact absurd mine.symm notSystem
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        rw [old] at mine
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had fun same => notOurs (same.symm.trans mine)
        have new : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
        refine .of_same ?_
        rw [new, old]
        exact ⟨rfl, UInt64.le_iff_toNat_le.mpr more⟩
    · refine ⟨fun there => absurd (look_foreign mine) there, fun _ => ?_⟩
      by_cases now : (c'.acctOrEmpty k).owner = dep.progId
      · cases get : c'.accts k with
        | none =>
          simp only [Chain.acctOrEmpty, get] at now
          exact absurd now.symm notSystem
        | some a' =>
          have new : c'.acctOrEmpty k = a' := by simp only [Chain.acctOrEmpty, get]
          rw [new] at now
          have zeros := rules.assignZeroInit dep.progId k a' (fun same => notOurs same.symm) (by
            cases had : c.accts k with
            | none => exact .inl rfl
            | some a =>
              refine .inr ⟨a, rfl, ?_⟩
              simpa only [Chain.acctOrEmpty, had] using mine) get now
          unfold at_
          rw [new]
          exact look_blank fun i few inside => zeros i (by omega)
      · exact look_foreign now

theorem reap_quiet (good : Good pid c) (k : Pubkey) : Kept pid c (reapZeroLamportAccounts c) k := by
  refine ⟨fun there => ?_, fun none_ => ?_⟩
  · have full := good.live k there
    cases had : c.accts k with
    | none => exact absurd (by simp only [Chain.acctOrEmpty, had]) full
    | some a =>
      have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
      have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ full⟩
      refine .of_eq ?_
      rw [old]
      simp only [Chain.acctOrEmpty, kept]
  · cases get : (reapZeroLamportAccounts c).accts k with
    | none =>
      refine look_empty ?_
      simp only [Chain.acctOrEmpty, get]
      rfl
    | some a =>
      have had := (reapZeroLamportAccounts_accts_some.mp get).1
      have same : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
        simp only [Chain.acctOrEmpty, get, had]
      unfold at_ at none_ ⊢
      rw [same]
      exact none_

/-- **The rule for sentences over histories.** What every allowed instruction of the program keeps, and what holds as
long as nothing happens to the records, holds at the end of a history if it held at its start. -/
theorem carry {dep : Deployment} (program : dep.entrypoint = dispatch) (notSystem : dep.progId ≠ systemProgId)
    (Inv : Chain → Prop) (allowed : TxEntry → Prop)
    (ours : ∀ c c' accounts signers data calls, allowed (.ours accounts signers data calls) → Good dep.progId c →
      Change dep.progId signers c c' → Inv c → Inv c')
    (quiet : ∀ c c', (∀ k, Kept dep.progId c c' k) → Inv c → Inv c') {entries : List TxEntry}
    (path : HistoryPath (EntryStep dep) c entries c') (all : ∀ e ∈ entries, allowed e) (good : Good dep.progId c)
    (start : Inv c) : Good dep.progId c' ∧ Inv c' := by
  induction path with
  | nil => exact ⟨good, start⟩
  | @entry a b _ e _ step _ ih =>
    have later := fun e' listed => all e' (List.mem_cons_of_mem _ listed)
    cases e with
    | ours accounts signers data calls =>
      have change := ours_step program notSystem good step
      exact ih later (good.after change) (ours _ _ _ _ _ _ (all _ List.mem_cons_self) good change start)
    | other p =>
      have none_ := other_quiet notSystem step
      exact ih later (good.quiet none_) (quiet _ _ none_ start)
  | reap _ ih =>
    have none_ := reap_quiet good
    exact ih all (good.quiet none_) (quiet _ _ none_ start)
  | @time a b _ _ _ accts _ ih =>
    have none_ (k : Pubkey) : Kept dep.progId a b k := .of_eq (by simp only [Chain.acctOrEmpty, accts])
    exact ih all (good.quiet none_) (quiet _ _ none_ start)

theorem reached_good {dep : Deployment} (reached : Reached dispatch dep c) : Good dep.progId c := by
  obtain ⟨program, notSystem, c₀, _, fresh, path⟩ := reached
  have none_ (k : Pubkey) : at_ dep.progId c₀ k = .none := look_foreign (fresh.unowned k)
  refine (carry program notSystem (fun _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) path (fun _ _ => trivial) ⟨?_, ?_, ?_⟩ trivial).1
  · exact fun k there => absurd (none_ k) there
  · intro k R seen
    cases (none_ k).symm.trans seen
  · intro k P seen
    cases (none_ k).symm.trans seen

/-! ### The sentences -/

theorem sharesAreCovered : SharesAreCovered := by
  intro dep c pool receipts reached isPool distinct each
  have good := reached_good reached
  have seen (k : Pubkey) (listed : k ∈ receipts) : at_ dep.progId c k = .receipt (receiptAt c k) :=
    look_receipt (each k listed).1.2
  refine ⟨?_, fun k listed => ?_⟩
  · have covered := good.covered pool _ (look_pool isPool.2) receipts distinct
    rw [sum_same (g := fun k => (receiptAt c k).shares.toNat) receipts fun k listed => ?_] at covered
    · exact covered.imp id fun ⟨zero, none_⟩ => ⟨congrArg UInt64.toNat zero, none_⟩
    · unfold sharesOf
      rw [seen k listed]
      exact ite_eq_left (each k listed).2
  · obtain ⟨_, _, asked⟩ := good.home k _ (seen k listed)
    exact asked.1

theorem myReceiptStaysMine : MyReceiptStaysMine := by
  intro dep c c' history k reached path isReceipt unsigned
  have good := reached_good reached
  have was : at_ dep.progId c k = .receipt (receiptAt c k) := look_receipt isReceipt.2
  have done := (carry reached.1 reached.2.1 (fun x => Same (c.acctOrEmpty k) (x.acctOrEmpty k))
    (fun e => ∀ accounts signers data calls, e = .ours accounts signers data calls →
      (receiptAt c k).owner ∉ signers)
    (fun a b _ signers _ _ allowed _ change same => ?_) (fun a b quiet same => ?_) path
    (fun e listed _ _ _ _ is => unsigned _ _ _ _ (is ▸ listed)) good (.of_eq rfl)).2
  · exact ⟨⟨done.live isReceipt.1, by
      rw [done.1]
      exact isReceipt.2⟩, done⟩
  · have now : at_ dep.progId a k = .receipt (receiptAt c k) := same.look.trans was
    have there : at_ dep.progId a k ≠ .none := fun none_ => by
      cases now.symm.trans none_
    have kept : Kept dep.progId a b k := by
      cases change with
      | newPool _ free _ _ _ rest _ =>
        exact rest k fun is => there (is ▸ free)
      | receipt pool _ _ _ signed _ _ _ rest =>
        refine rest k (fun is => ?_) fun is => ?_
        · subst is
          cases now.symm.trans pool
        · subst is
          exact allowed _ _ _ _ rfl (signed _ now)
    exact same.trans (kept.1 there)
  · refine same.trans ((quiet k).1 fun none_ => ?_)
    cases (same.look.trans was).symm.trans none_

theorem poolRulesStay : PoolRulesStay := by
  intro dep c c' history k reached path isPool
  have good := reached_good reached
  have was : at_ dep.progId c k = .pool (poolAt c k) := look_pool isPool.2
  have thousand {x : Chain} {P : Pool} (good : Good dep.progId x) (seen : at_ dep.progId x k = .pool P)
      (some_ : P.totalShares ≠ 0) : 1000 ≤ P.totalShares.toNat := by
    have := (good.covered k P seen [] List.nodup_nil).resolve_right fun zero => some_ zero.1
    simpa using this
  have done := carry reached.1 reached.2.1 (fun x => ∃ total, at_ dep.progId x k =
      .pool { poolAt c k with totalShares := total } ∧ ((poolAt c k).totalShares ≠ 0 → 1000 ≤ total.toNat))
    (fun _ => True) (fun a b _ signers _ _ _ good change so => ?_) (fun a b quiet so => ?_) path
    (fun _ _ => trivial) good ⟨(poolAt c k).totalShares, was, thousand good was⟩
  · obtain ⟨good', total, now, many⟩ := done
    obtain ⟨is, same⟩ := of_pool now
    have total_ : (poolAt c' k).totalShares = total := (congrArg Pool.totalShares same).symm
    refine ⟨⟨good'.live k fun none_ => ?_, is⟩, ?_, fun some_ => ?_⟩
    · cases now.symm.trans none_
    · rw [total_]
      exact same.symm
    · rw [total_]
      exact UInt64.le_iff_toNat_le.mpr (many some_)
  · obtain ⟨total, now, many⟩ := so
    cases change with
    | @newPool p P _ free _ _ _ rest _ =>
      refine ⟨total, (rest k fun is => ?_).look.trans now, many⟩
      subst is
      cases free.symm.trans now
    | @receipt p r P total' pool after old _ _ _ follows _ rest =>
      by_cases here : k = p
      · subst here
        cases pool.symm.trans now
        refine ⟨total', after, fun some_ => ?_⟩
        have many := many some_
        have few := good.covered k _ pool [r] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at few
        rw [sharesOf_own old] at few
        change _ ≤ total.toNat ∨ total = 0 ∧ _ at few
        change total = 0 ∧ _ ∨ _ = total.toNat + _ ∧ _ at follows
        have positive : total ≠ 0 := fun zero => by
          rw [zero] at many
          exact absurd many (by decide)
        have few := few.resolve_right fun no => positive no.1
        have follows := follows.resolve_left fun no => positive no.1
        omega
      · refine ⟨total, (rest k here fun is => ?_).look.trans now, many⟩
        subst is
        rcases old with none_ | ⟨R, seen, -⟩
        · cases none_.symm.trans now
        · cases seen.symm.trans now
  · obtain ⟨total, now, many⟩ := so
    exact ⟨total, (quiet k).look.trans now, many⟩

/-- No pool is at the address of the System program. -/
theorem pool_real {dep : Deployment} {k : Pubkey} (reached : Reached dispatch dep c) (isPool : IsPool c dep.progId k) :
    k ≠ Pubkey.zero := by
  obtain ⟨program, notSystem, c₀, _, fresh, path⟩ := reached
  have nothing (k : Pubkey) : at_ dep.progId c₀ k = .none := look_foreign (fresh.unowned k)
  have good : Good dep.progId c₀ := by
    refine ⟨fun k there => absurd (nothing k) there, fun k R seen => ?_, fun k P seen => ?_⟩
    · cases (nothing k).symm.trans seen
    · cases (nothing k).symm.trans seen
  refine (carry program notSystem (fun x => ∀ k P, at_ dep.progId x k = .pool P → k ≠ Pubkey.zero) (fun _ => True)
    (fun a b _ _ _ _ _ _ change so k P seen => ?_) (fun a b quiet so k P seen => so k P ((quiet k).look ▸ seen)) path
    (fun _ _ => trivial) good fun k P seen => ?_).2 k _ (look_pool isPool.2)
  · cases change with
    | @newPool p _ real _ _ _ _ rest _ =>
      by_cases here : k = p
      · exact here ▸ real
      · exact so k P ((rest k here).look ▸ seen)
    | @receipt p r _ _ pool _ _ new _ _ _ _ rest =>
      by_cases here : k = p
      · exact here ▸ so p _ pool
      by_cases isReceipt : k = r
      · subst isReceipt
        rcases new with none_ | ⟨_, there, -⟩
        · cases none_.symm.trans seen
        · cases there.symm.trans seen
      · exact so k P ((rest k here isReceipt).look ▸ seen)
  · cases (nothing k).symm.trans seen

end Percolator.BufferPools.Proofs.History

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.History."
