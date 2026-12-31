import Percolator.Oracles.Proofs.PriceFromTheFeed
import Percolator.Oracles.Proofs.AdapterCrankReal
import Percolator.Core.Proofs.StoryBegin
import Percolator.Core.Proofs.StoryPath

/-!
# The example of issue #447: what both programs start from

Core makes a DEX (InitDex) and a market whose price key is the address that the adapter signs with (CreateMarket). Then
the adapter's account and a feed are added. Here are also the steps that other programs make, seen from either side.
Nothing of the adapter is run here.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.PriceFromTheFeed.Example

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.Core
open Percolator.Core.Audit Percolator.Oracles.Audit Percolator.Oracles.Audit.AdapterHistory
open Percolator.Oracles.Audit.PriceFromTheFeed
open Percolator.Oracles.Audit.AdapterCrank (Crank)
open Percolator.Core.Audit.Cranks (Price)
open Percolator.BufferPools.Audit.ShareValue (Step)
open Percolator.Core.Proofs.Story (World chain dex market mint payer vault nothingYet blank withDex keys)
open Percolator.Oracles.Proofs.AdapterRuns (pid adapter authority bump feed source)
open Percolator.Oracles.Proofs.AdapterCrankReal (update)

abbrev coreId : Pubkey := Percolator.Core.Proofs.Story.program

def ada : Deployment :=
  .anyone pid Percolator.Oracle.Adapter.dispatch ConcreteIsOffCurvePda fun k => k = authority

abbrev core : Deployment := Percolator.Core.Proofs.Story.dep

/-! ### Core: a DEX and a market -/

/-- A market with the terms of `Story.terms`, whose price key is `authority`. -/
def body : Percolator.Core.Proofs.Story.Body :=
  ⟨coreId, 10000000, Percolator.Core.Proofs.Story.words Percolator.Rec.Market.size.toNat ([
    (0, 1407374884900981581), (8, 1), (16, 10), (48, 13557861415675470086), (56, 3939858686899586268),
    (64, 4158163783651364889), (72, 14698329174620338418), (80, 27), (176, 28), (208, 6000), (216, 5000), (224, 50),
    (232, 10), (240, 800), (248, 1000000000000), (256, 1), (264, 100), (288, 1000), (296, 4611686018427387904),
    (304, 4611686018427387904), (312, 4611686018427387904),
    (448, 4611686018427387904)] ++ Percolator.Core.Proofs.Story.poolWords)⟩

def created : World :=
  { withDex with dex := Percolator.Core.Proofs.Story.dexOf Percolator.Core.Proofs.Story.vaultWords 2, market := body }

open Percolator.Core.Proofs.Story in
theorem marketMade : Leads withDex (createMetas .one authority) [market]
    (Percolator.Core.Proofs.CreateMarket.dataOf Percolator.Core.Proofs.Story.terms) created := by
  refine Percolator.Core.Proofs.Story.create_step small_withDex .one authority terms created.dex body
    (by decide +kernel) ?_ ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ (fun is => is.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

/-! ### Accounts of others come in -/

def put (c : Chain) (a : ChainAcct) : Chain :=
  { c with
    accts := fun k => if k = a.key then some a else c.accts k
    keysConsistent := fun k b is => by
      split at is
      · next same => exact (Option.some.inj is) ▸ same.symm
      · exact c.keysConsistent k b is }

theorem holds_put (c : Chain) (a : ChainAcct) (k : Pubkey) :
    (put c a).acctOrEmpty k = if k = a.key then a else c.acctOrEmpty k := by
  by_cases h : k = a.key
  all_goals simp [Chain.acctOrEmpty, put, h]

/-- A program `p` that is not ours brings a new account: its own, or one of zeros that it gives away. -/
theorem added {dep : Deployment} {c : Chain} {a : ChainAcct} {p : Pubkey} (new : c.accts a.key = none)
    (notOurs : p ≠ dep.progId) (notToken : p ≠ splTokenProgId)
    (fair : a.owner = p ∨ a.data.data.all (· = 0) = true) : EntryStep dep c (.other p) (put c a) := by
  refine .other notOurs ⟨Nat.le_refl _, fun k b was _ => ?_, fun target k b other before is owns i inside => ?_,
    fun no => absurd no notToken⟩ rfl
  · have : k ≠ a.key := fun same => by
      rw [same, new] at was
      cases was
    exact ⟨b.lamports, Nat.le_refl _, (show (if k = a.key then some a else c.accts k) = _ from
      (ite_eq_right this).trans was)⟩
  · change (if k = a.key then some a else c.accts k) = some b at is
    split at is
    · obtain rfl := Option.some.inj is
      rcases fair with own | zero
      · exact absurd (owns.symm.trans own) other
      · unfold byteArrayRead
        split
        all_goals first
          | rfl
          | exact of_decide_eq_true (Array.all_eq_true.mp zero i inside)
    · rcases before with none_ | ⟨x, some_, not_⟩
      · rw [none_] at is
        cases is
      · rw [some_] at is
        exact absurd owns (Option.some.inj is ▸ not_)

/-- An account that a successful call cannot write stays. Nothing has to be run to see this. -/
theorem untouched {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (j : Pubkey) (no : ∀ m ∈ d.metas, m.isWritable = true → m.key ≠ j) : d.committed.accts j = d.c.accts j := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  rw [committed]
  rcases commitIx_accts_cases d.c d.metas d.sg post j with same | ⟨_, _, _, writable, _⟩
  · exact same
  · obtain ⟨m, member, both⟩ := List.any_eq_true.mp writable
    rw [Bool.and_eq_true] at both
    exact absurd (eq_of_beq both.1) (no m member both.2)

/-- An instruction of another program that writes one account of its own, as the other side sees it. -/
theorem others {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {dep : Deployment} (d : Attempt entry op n)
    (ok : d.ok) {k p : Pubkey} (only : ∀ m ∈ d.metas, m.isWritable = true → m.key = k)
    (before_ : (d.c.accts k).map (·.owner) = some p) (after_ : (d.committed.accts k).map (·.owner) = some p)
    (notOurs : p ≠ dep.progId) (notToken : p ≠ splTokenProgId) : EntryStep dep d.c (.other p) d.committed := by
  obtain ⟨a, was, owned⟩ := Option.map_eq_some_iff.mp before_
  obtain ⟨b, is, stays⟩ := Option.map_eq_some_iff.mp after_
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have kept : ∀ j ≠ k, d.committed.accts j = d.c.accts j := fun j other =>
    untouched d ⟨post, run, accepted⟩ j fun m member writable same => other (same.symm.trans (only m member writable))
  have clock : d.committed = { d.c with accts := d.committed.accts, keysConsistent := d.committed.keysConsistent } := by
    rw [committed]
    rfl
  refine .other notOurs ⟨?_, fun j x there not_ => ?_, fun target j x other before now owns => ?_,
    fun no => absurd no notToken⟩ clock
  · rw [committed]
    exact Nat.le_refl _
  · have : j ≠ k := fun same => by
      rw [same, was] at there
      exact not_ (Option.some.inj there ▸ owned)
    exact ⟨x.lamports, Nat.le_refl _, (kept j this).trans there⟩
  · by_cases same : j = k
    · rw [same, is] at now
      exact absurd (owns.symm.trans (Option.some.inj now ▸ stays)) other
    · rw [kept j same] at now
      rcases before with none_ | ⟨y, some_, not_⟩
      · rw [none_] at now
        cases now
      · rw [some_] at now
        exact absurd owns (Option.some.inj now ▸ not_)

/-! ### The adapter: Init and Record -/

/-- The account that names Core, as Init takes it. -/
def coreProgram : ChainAcct := ⟨coreId, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩

/-- A custom feed: 100, published in slot 1000. -/
def feedAccount : ChainAcct :=
  Percolator.Oracles.Proofs.AdapterRuns.feedAccount feed
    (Percolator.Oracles.Proofs.AdapterRuns.bytes 32 [(0, u32ToLeBytes MAGIC_FEED), (8, u64ToLeBytes 100_000_000),
      (24, u64ToLeBytes 1000)])

/-- An account of the adapter program that is all zeros. -/
def fresh : ChainAcct :=
  Percolator.Oracles.Proofs.AdapterRuns.adapterAccount Percolator.Oracles.Proofs.AdapterRuns.fresh

def beside : Chain := put (put (chain created) coreProgram) feedAccount
def given_ : Chain := put beside fresh

open Percolator.Core.Proofs.Story in
/-- An adapter has no byte that no field covers: marker and record fix its data. -/
theorem same_adapter {a b : ByteArray} (sizeA : a.size = Rec.Adapter.size.toNat)
    (sizeB : b.size = Rec.Adapter.size.toNat) (marker : byteArrayReadU32 a 0 = byteArrayReadU32 b 0)
    (same : Rec.Adapter.readBytes a = Rec.Adapter.readBytes b) : a = b := by
  refine same_data (sizeA.trans sizeB.symm) ?_
  rw [sizeB]
  simp only [Rec.Adapter.readBytes, Rec.Adapter.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, k1, k2, k3, w1, w2, k4, k5, k6, k7, k8, v1, v2, v3, v4, b1, b2, b3, b4, b5, b6, b7, q1, q2, q3,
    q4, q5, q6, q7, dex, number⟩ := same
  have head := ((((same32 marker).join (same8 h1)).join (same8 h2)).join (same8 h3)).join (same8 h4)
  have feed := ((((head.join (sameKey k1)).join (sameKey k2)).join (sameKey k3)).join (same64 w1)).join (same64 w2)
  have keys := ((((feed.join (sameKey k4)).join (sameKey k5)).join (sameKey k6)).join (sameKey k7)).join (sameKey k8)
  have average := (((keys.join (same64 v1)).join (same64 v2)).join (same64 v3)).join (same64 v4)
  have base := ((((((average.join (same64 b1)).join (same64 b2)).join (same64 b3)).join (same64 b4)).join
    (same64 b5)).join (same64 b6)).join (same64 b7)
  have quote := ((((((base.join (same64 q1)).join (same64 q2)).join (same64 q3)).join (same64 q4)).join
    (same64 q5)).join (same64 q6)).join (same64 q7)
  exact (quote.join (sameKey dex)).join (same64 number)

/-- A byte of `AdapterRuns.bytes`, found without walking the list of bytes: much faster for the kernel. -/
theorem read_byte (size : Nat) (fields : List (Nat × List UInt8)) (i : Nat) :
    byteArrayRead (Percolator.Oracles.Proofs.AdapterRuns.bytes size fields) i =
      if i < size then (fields.findSome? fun f => if f.1 ≤ i then f.2[i - f.1]? else none).getD 0 else 0 := by
  unfold byteArrayRead Percolator.Oracles.Proofs.AdapterRuns.bytes
  simp only [ByteArray.size, List.size_toArray, List.length_map, List.length_range]
  split
  · next h =>
    change (List.map _ (List.range size))[i]'(by simpa using h) = _
    rw [List.getElem_map, List.getElem_range]
  · rfl

/-- The record that is written in `AdapterRuns.bytes` is this one: compared field by field. `defs` are definitions to
unfold. -/
syntax "adapter_record" " [" ident,* "]" : tactic
macro_rules
  | `(tactic| adapter_record [$defs,*]) => do
    let own ← defs.getElems.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
    `(tactic| (
      simp only [Percolator.Oracles.Proofs.AdapterRuns.adapterAccount, Rec.Adapter.readBytes, byteArrayReadPubkey,
        byteArrayReadU64, byteArrayReadU32, read_byte, Rec.Adapter.mk.injEq, $own,*]
      decide +kernel))

/-- The adapter's account after a call that changes only its data, from the record that the call leaves. -/
theorem adapter_now {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (old : ByteArray) {data : ByteArray}
    (was : d.c.acctOrEmpty adapter = Percolator.Oracles.Proofs.AdapterRuns.adapterAccount old)
    (only : d.after.acctOrEmpty adapter =
      { d.c.acctOrEmpty adapter with data := (d.after.acctOrEmpty adapter).data })
    (size : (d.after.acctOrEmpty adapter).data.size = Rec.Adapter.size.toNat)
    (will : data.size = Rec.Adapter.size.toNat)
    (marker : byteArrayReadU32 (d.after.acctOrEmpty adapter).data 0 = byteArrayReadU32 data 0)
    (record : Rec.Adapter.readBytes (d.after.acctOrEmpty adapter).data = Rec.Adapter.readBytes data) :
    d.committed.acctOrEmpty adapter = Percolator.Oracles.Proofs.AdapterRuns.adapterAccount data :=
  Percolator.Core.Proofs.Story.data_now (o := ⟨pid, 1_000_000, old⟩) (b := ⟨pid, 1_000_000, data⟩) ok was only
    ⟨rfl, rfl, show (1_000_000 : UInt64) ≠ 0 by decide⟩ (same_adapter size will marker record)

/-- A successful call that can write one account only leaves the chain with that account replaced. So what comes after it
speaks of a chain that is written down. -/
theorem committed_put {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (a : ChainAcct) (only : ∀ m ∈ d.metas, m.isWritable = true → m.key = a.key) (live : a.lamports ≠ 0)
    (is : d.committed.acctOrEmpty a.key = a) : d.committed = put d.c a := by
  have now : d.committed.accts a.key = some a := by
    cases there : d.committed.accts a.key with
    | some x =>
      simp only [Chain.acctOrEmpty, there] at is
      rw [is]
    | none =>
      simp only [Chain.acctOrEmpty, there] at is
      exact absurd (congrArg (·.lamports) is).symm live
  have accts : d.committed.accts = (put d.c a).accts := by
    funext j
    by_cases same : j = a.key
    · rw [same, now]
      exact (ite_eq_left rfl).symm
    · rw [untouched d ok j fun m member writable is_ => same (is_.symm.trans (only m member writable))]
      exact (ite_eq_right same).symm
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  rw [committed] at accts ⊢
  unfold commitIx put at accts ⊢
  dsimp only at accts ⊢
  simp only [accts]

/-- One successful call of a program that makes no address sign as a step of its history. -/
theorem ours {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {offCurve : IsOffCurvePda}
    {isPda : Pubkey → Prop} (d : Attempt entry op n) (ok : d.ok) (signers : ∀ k ∈ d.sg, ¬ offCurve k) :
    EntryStep (.anyone d.pid entry offCurve isPda) d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [committed]
  exact .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    (fun k signs => .inl ⟨trivial, fun off => absurd off (signers k signs)⟩) d.fits d.unlinked run calls accepted

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.PriceFromTheFeed.Example."

end Percolator.Oracles.Proofs.PriceFromTheFeed.Example
