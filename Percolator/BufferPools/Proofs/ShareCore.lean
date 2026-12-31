import Percolator.Core.Proofs.BankruptcyBufferRows
import Percolator.Core.Proofs.RowTables
import Percolator.BufferPools.Audit.ShareValue

/-!
# What Core does to the money behind a pool

For a fixed pool record `p` at `k`, of either kind, from any chain that Core can be in. Nothing here looks at the
account of the pool itself.
* `backing_quiet`: other programs, the removal of empty accounts and time leave the money behind the pool.
* `paired_run`: after an instruction of Core the market is still the pool's, or it has ended with nothing in it.
* `bankruptcyBuffer_run`: an instruction of Core that the pool does not sign takes from a bankruptcy buffer at most the
  losses beyond the positions' own money.
* `runs_all`: a bound for each instruction of Core gives the bound for all that run in one step.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareCore

open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPoolsModule.Rec
open Percolator.Core.Audit Percolator.Core.Audit.Headline Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never Percolator.BufferPools.Audit.ShareValue

variable {core : Deployment} {p : Pool} {k : Pubkey} {a b c : Chain}

theorem backing_unpaired (not : ¬ PairedWith core p k a) : backing core p k a = 0 := ite_eq_left not

theorem backing_paired (is : PairedWith core p k a) : backing core p k a =
    if p.poolKind = 0 then crossMarginTotal (marketAt a p.market) else (marketAt a p.market).bankruptcyBuffer.toNat :=
  ite_eq_right (not_not_intro is)

theorem reached_then {es : List TxEntry} (reached : Reached Percolator.Core.program core a)
    (path : HistoryPath (EntryStep core) a es b) : Reached Percolator.Core.program core b := by
  obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, path_append before path⟩

/-- A step without an instruction of Core leaves the pool's market with all its data. -/
theorem paired_quiet (reached : Reached Percolator.Core.program core a) (quiet : Quiet core.progId a b)
    (is : PairedWith core p k a) : PairedWith core p k b ∧ marketAt b p.market = marketAt a p.market := by
  have holds : (a.acctOrEmpty p.market).lamports ≠ 0 :=
    ((reached_sane opsStep reached).2 p.dex).2.2.2 _ (.inr (.inl is.1))
  obtain ⟨owner, data, -⟩ := quiet.stays _ is.1.1 holds
  have same : marketAt b p.market = marketAt a p.market := congrArg Rec.Market.readBytes data
  refine ⟨?_, same⟩
  unfold PairedWith at is ⊢
  rw [same]
  refine ⟨?_, is.2⟩
  have m := is.1
  unfold MarketOf at m ⊢
  rw [same, data]
  exact ⟨owner, m.2⟩

theorem backing_quiet (reached : Reached Percolator.Core.program core a) (quiet : Quiet core.progId a b) :
    backing core p k a ≤ backing core p k b := by
  by_cases is : PairedWith core p k a
  · obtain ⟨still, same⟩ := paired_quiet reached quiet is
    rw [backing_paired is, backing_paired still, same]
    exact Nat.le_refl _
  · rw [backing_unpaired is]
    exact Nat.zero_le _

/-- After any entry the market is still the pool's, with its rules, or it has ended. -/
theorem paired_run {e : TxEntry} (reached : Reached Percolator.Core.program core a) (run : EntryStep core a e b)
    (is : PairedWith core p k a) :
    (PairedWith core p k b ∧ OnlyMarketCounters (marketAt a p.market) (marketAt b p.market)) ∨
    (Ended (marketAt a p.market) ∧ (b.acctOrEmpty p.market).data.size = 0) := by
  have each := Core.Proofs.MarketEach.marketOpSteps
  have last := marketsLast_entry each reached (reached_statuses each reached) run
  refine (last.stays _ _ is.1).imp (fun ⟨still, rules, _⟩ => ⟨⟨still, ?_⟩, rules⟩) id
  have now : marketAt b p.market = _ := rules
  rw [now]
  exact is.2

/-- What an instruction of Core takes from a bankruptcy buffer whose pool does not sign it. -/
theorem bankruptcyBuffer_run {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (reached : Reached Percolator.Core.program core a) (run : EntryStep core a (.ours metas sg data calls) b)
    (kind : p.poolKind ≠ 0) (real : k ≠ Pubkey.zero) (unsigned : k ∉ sg) :
    backing core p k a ≤ backing core p k b + lostBeyond core p ⟨a, b, metas, sg⟩ := by
  by_cases is : PairedWith core p k a
  · have key : (marketAt a p.market).bankruptcyBufferAuth = k := by
      have := is.2.2
      rwa [ite_eq_right kind] at this
    rw [backing_paired is, ite_eq_right kind]
    rcases paired_run reached run is with ⟨still, -⟩ | ⟨ended, -⟩
    · rw [backing_paired still, ite_eq_right kind]
      have falls := (Core.Proofs.BankruptcyBuffer.bankruptcyBufferPaysOnlyPriceRisk_holds core p.dex p.market a b metas
          sg
        ⟨reached.1, (reached_sane opsStep reached).2 p.dex, data, calls, run⟩ is.1 (key ▸ unsigned)).1
        fun _ => key ▸ real
      have bound : (marketAt a p.market).bankruptcyBuffer.toNat - (marketAt b p.market).bankruptcyBuffer.toNat ≤
        lostBeyond core p ⟨a, b, metas, sg⟩ := falls
      omega
    · have none : (marketAt a p.market).bankruptcyBuffer = 0 := ended.2.2.2.2.2.1
      rw [none]
      exact Nat.zero_le _
  · rw [backing_unpaired is]
    exact Nat.zero_le _

/-- An instruction of Core that is not Op 12 takes nothing from a bankruptcy buffer whose pool does not sign it. -/
theorem onlyOp12Pays {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (reached : Reached Percolator.Core.program core a) (run : EntryStep core a (.ours metas sg data calls) b)
    (kind : p.poolKind ≠ 0) (real : k ≠ Pubkey.zero) (unsigned : k ∉ sg)
    (other : byteArrayRead data 0 ≠ IxOp.liquidate) : backing core p k a ≤ backing core p k b := by
  by_cases is : PairedWith core p k a
  · have key : (marketAt a p.market).bankruptcyBufferAuth = k := by
      have := is.2.2
      rwa [ite_eq_right kind] at this
    rw [backing_paired is, ite_eq_right kind]
    rcases paired_run reached run is with ⟨still, -⟩ | ⟨ended, -⟩
    · rw [backing_paired still, ite_eq_right kind]
      exact UInt64.le_iff_toNat_le.mp (Core.Proofs.BankruptcyBuffer.onlyOp12Pays
          Core.Proofs.BankruptcyBuffer.bankruptcyBufferOpStep_all reached.1
        ((reached_sane opsStep reached).2 p.dex) run is.1 (key ▸ unsigned) (key ▸ real) other)
    · have none : (marketAt a p.market).bankruptcyBuffer = 0 := ended.2.2.2.2.2.1
      rw [none]
      exact Nat.zero_le _
  · rw [backing_unpaired is]
    exact Nat.zero_le _

/-- A bound for each instruction of Core, on any chain that Core can be in, gives the bound for all of them. -/
theorem runs_all {runs : List CoreRun} (reached : Reached Percolator.Core.program core a)
    (path : CoreRuns core a runs c) (lost : CoreRun → Nat)
    (each : ∀ r ∈ runs, Reached Percolator.Core.program core r.before →
      (∃ data calls, EntryStep core r.before (.ours r.metas r.signers data calls) r.after) →
      backing core p k r.before ≤ backing core p k r.after + lost r) :
    backing core p k a ≤ backing core p k c + (runs.map lost).sum := by
  induction path with
  | nil => exact Nat.le_add_right _ _
  | @core a b _ metas sg data calls runs run _ ih =>
    have first := each _ List.mem_cons_self reached ⟨data, calls, run⟩
    have rest := ih (reached_then reached (.entry run (.nil _))) fun r m => each r (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    dsimp only at first
    omega
  | other run _ ih =>
    exact Nat.le_trans (backing_quiet reached (quiet_other reached.2.1 run))
      (ih (reached_then reached (.entry run (.nil _))) each)

/-- The bankruptcy buffer pays at most the losses beyond the positions' own money, in all instructions of Core of one
    step. -/
theorem bankruptcyBuffer_runs {runs : List CoreRun} (reached : Reached Percolator.Core.program core a)
    (path : CoreRuns core a runs c) (kind : p.poolKind ≠ 0) (real : k ≠ Pubkey.zero)
    (unsigned : ∀ r ∈ runs, k ∉ r.signers) :
    backing core p k a ≤ backing core p k c + (runs.map (lostBeyond core p)).sum :=
  runs_all reached path _ fun r m before ⟨_, _, run⟩ => bankruptcyBuffer_run before run kind real (unsigned r m)

/-- If no instruction of Core in the step takes from it, the money behind the pool does not fall. -/
theorem keeps_runs {runs : List CoreRun} (reached : Reached Percolator.Core.program core a)
    (path : CoreRuns core a runs c) (each : ∀ r ∈ runs, backing core p k r.before ≤ backing core p k r.after) :
    backing core p k a ≤ backing core p k c := by
  have all := runs_all reached path (fun _ => 0) fun r m _ _ => each r m
  have zero : ∀ l : List CoreRun, (l.map fun _ => 0).sum = 0 := fun l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  rwa [zero, Nat.add_zero] at all

end Percolator.BufferPools.Proofs.ShareCore

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ShareCore."
