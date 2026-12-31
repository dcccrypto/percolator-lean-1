import LeanSVM.Verify.PassedWalkAttempt
import Percolator.Core.Audit.Positions
import Percolator.Core.Impl.PortfolioWalk
import Percolator.Core.Proofs.Words

/-!
# What a successful refresh or Op 12 says about its accounts

For any program that runs the shared `walk` on an `Attempt`: which accounts it accepts, that they are exactly the
markets of the portfolio's positions, that nothing else changes, and that the result depends only on the state.
What the written numbers are is not here.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioAttempt
open Percolator.Core.Audit (positionIn)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written)

variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}
  {cap : State → UInt64} {mk : State → LeanSVM.Writes → LeanSVM.Writes} {entry : Ptr → SolanaM Unit} {op : UInt8}

/-! ### The mark of a closed position -/

/-- `walk`'s last writes: the word that says the call closed a position, if `marks` says so. -/
def markIf (marks : State → Bool) : State → LeanSVM.Writes → LeanSVM.Writes :=
  fun s next => LeanSVM.Verify.DslBranch.condWrites (marks s) (.put 0 Rec.Portfolio.bankruptWord next) next

def markWords (b : Bool) : Contract.Words := if b then [(0, Rec.Portfolio.bankruptWord)] else []

theorem markIf_words {marks : State → Bool} (s : State) (next : LeanSVM.Writes) :
    (markIf marks s next).words = markWords (marks s) ++ next.words := by
  unfold markIf markWords LeanSVM.Verify.DslBranch.condWrites
  cases marks s <;> rfl

theorem ok_bind {α β : Type} {a : Except UInt64 α} {f : α → Except UInt64 β} {b : β}
    (h : (a >>= f) = .ok b) : ∃ v, a = .ok v ∧ f v = .ok b := by
  cases a with
  | error e => cases h
  | ok v => exact ⟨v, rfl, h⟩

theorem ok_forM {α : Type} {f : α → Except UInt64 Unit} : ∀ {l : List α}, l.forM f = .ok () → ∀ a ∈ l, f a = .ok ()
  | [], _, _, h => nomatch h
  | b :: l, h, a, m => by
    change (f b >>= fun _ => l.forM f) = .ok () at h
    obtain ⟨_, first, rest⟩ := ok_bind h
    rcases List.mem_cons.mp m with rfl | later
    · exact first
    · exact ok_forM rest a later

/-- What a successful call says about the accounts and the data. -/
structure Checked (x : Query.Inputs (Fin 2)) : Prop where
  dex : ({ owner := .program, minSize := Rec.Dex.size, exactSize := some Rec.Dex.size, tag := some (0, Rec.Dex.marker),
           errTag := PErr.invalidMagic } : AccountSpec (Fin 2)).Sat x 0
  pfl : ({ writable := true, owner := .program, minSize := Rec.Portfolio.accountSize,
           exactSize := some Rec.Portfolio.accountSize, tag := some (0, Rec.Portfolio.marker), errTag :=
             PErr.invalidMagic }
          : AccountSpec (Fin 2)).Sat x 1
  same : byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.dexOff.toNat = x.key 0
  data : chk.eval x = .ok ()

theorem read_ok {x : Query.Inputs (Fin 2)} {a : UInt64}
    (h : (guardedRead (walk len chk dec comp words cap mk).specs Err.invalidAccountData (walk len chk dec comp words cap
        mk).distinct
      (walk len chk dec comp words cap mk).read).eval x = .ok a) :
    Checked (chk := chk) x ∧ a = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.capitalOff.toNat := by
  obtain ⟨sat, -, read⟩ := (guardedRead_eval_ok_iff ..).mp h
  simp only [query_bind] at read
  obtain ⟨same, isSame, _, checked, _, data, word⟩ := read
  cases isSame
  cases word
  refine ⟨⟨sat _ (List.mem_cons_self ..), sat _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_, data⟩, rfl⟩
  simp only [Query.check] at checked
  split at checked
  next yes => exact of_decide_eq_true yes
  · cases checked

/-- The size of an account that fits in a transaction. -/
theorem size_eq {d : ByteArray} {n : UInt64} (bound : d.size < 2 ^ 64) (h : UInt64.ofNat d.size = n) :
    d.size = n.toNat := by
  rw [← h, UInt64.toNat_ofNat_of_lt' bound]

theorem small {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (fits : AgaveTxBounds c ms sg ix)
    {m : TxAccMeta} (h : m ∈ ms) : (c.acctOrEmpty m.key).data.size < 2 ^ 64 := by
  have := fits.2.1 m h
  omega

/-- A passed market, as the walk checked it. -/
structure Admitted (x : Query.Inputs (Fin 2)) (e : TrailEntry) : Prop where
  owner : e.acct.owner = x.pid
  size : UInt64.ofNat e.acct.data.size = Rec.Market.size
  tag : byteArrayReadU32 e.acct.data 0 = Rec.Market.marker
  lamports : e.acct.lamports ≠ 0
  writable : e.writable = true
  dex : byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat = x.key 0

theorem admit_ok {x : Query.Inputs (Fin 2)} {e : TrailEntry}
    (h : (walk len chk dec comp words cap mk).admit x e = .ok ()) : Admitted x e := by
  unfold Walk.admit at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, check, h⟩ := ok_bind h
  have sat := (AccountSpec.check_eval_ok_iff (l := len.toNat) none (walk len chk dec comp words cap mk).passed _).mp
      check
  have tag : byteArrayReadU32 e.acct.data (0 : UInt64).toNat = Rec.Market.marker := sat.tag _ _ rfl
  refine ⟨sat.owner, sat.exactSize _ rfl, tag, sat.lamports rfl, sat.writable rfl, ?_⟩
  by_cases same : byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat = x.key 0
  · exact same
  · simp [same] at h

/-- The input that the walk of the attempt `d` saw. -/
abbrev seenBy (d : Attempt entry op 2) : Query.Inputs (Fin 2) :=
  trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 d.enough) 2

theorem mem_key (d : Attempt entry op 2) (i : Fin 2) : ∃ m ∈ d.metas, m.key = d.key i :=
  ⟨_, List.getElem_mem _, rfl⟩

theorem mem_passed {R : Type} {read : ByteArray → R} {d : Attempt entry op 2} {a : AttemptAccount R}
    (h : a ∈ d.passed read) : ∃ m ∈ d.metas, m.key = a.key ∧ a = d.accountAt m read := by
  obtain ⟨m, listed, rfl⟩ := List.mem_map.mp h
  exact ⟨m, List.mem_of_mem_drop listed, rfl, rfl⟩

/-- What both calls checked. -/
structure Facts (d : Attempt entry op 2) : Prop where
  dex : DexOf d.c d.pid (d.key 0)
  pfl : PortfolioOf d.c d.pid (d.key 0) (d.key 1)
  pflThere : (d.c.acctOrEmpty (d.key 1)).lamports ≠ 0
  market : ∀ a ∈ d.passed Rec.Market.readBytes, MarketOf d.c d.pid (d.key 0) a.key ∧ a.old.lamports ≠ 0
  rising : ((d.passed Rec.Market.readBytes).map fun a => (marketAt d.c a.key).marketId.toNat).Pairwise (· < ·)

theorem facts (wf : (walk len chk dec comp words cap mk).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words cap mk).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls) : Facts d ∧ chk.eval (seenBy d) = .ok () := by
  obtain ⟨out, saw, -, evaluated, -, -, -, -, -⟩ := (walk len chk dec comp words cap mk).attempt wf d ran
  obtain ⟨-, admits, rising, -⟩ := Walk.eval_passed evaluated
  have checked : ∃ a, (guardedRead (walk len chk dec comp words cap mk).specs Err.invalidAccountData
      (walk len chk dec comp words cap mk).distinct (walk len chk dec comp words cap mk).read).eval (seenBy d) = .ok a
          := by
    unfold Walk.eval at evaluated
    dsimp only at evaluated
    split at evaluated
    · cases evaluated
    obtain ⟨a, read, -⟩ := ok_bind evaluated
    exact ⟨a, read⟩
  obtain ⟨_, checked⟩ := checked
  obtain ⟨checked, -⟩ := read_ok checked
  have key (i : Fin 2) : (seenBy d).key i = d.key i := (d.key_eq saw i).symm
  have acct (i : Fin 2) : (seenBy d).acct i = d.c.acctOrEmpty (d.key i) := by rw [saw.acct, key]
  have bound (i : Fin 2) : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    obtain ⟨m, listed, same⟩ := mem_key d i
    exact same ▸ small d.fits listed
  have rows := d.trailing_passed Rec.Market.readBytes
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, fun a member => ?_, ?_⟩, checked.data⟩
  · exact acct 0 ▸ checked.dex.owner.trans saw.program
  · exact size_eq (bound 0) (acct 0 ▸ checked.dex.exactSize _ rfl)
  · have h := checked.dex.tag _ _ rfl
    rw [acct] at h
    exact h
  · exact acct 1 ▸ checked.pfl.owner.trans saw.program
  · exact size_eq (bound 1) (acct 1 ▸ checked.pfl.exactSize _ rfl)
  · have h := checked.pfl.tag _ _ rfl
    rw [acct] at h
    exact h
  · have h := checked.same
    rw [acct, key] at h
    exact h
  · exact acct 1 ▸ checked.pfl.lamports rfl
  · have listed : (a.key, a.old) ∈ (d.passed Rec.Market.readBytes).map fun a => (a.key, a.old) :=
      List.mem_map.mpr ⟨a, member, rfl⟩
    rw [← rows] at listed
    obtain ⟨e, inRest, same⟩ := List.mem_map.mp listed
    have ok := admit_ok (admits e inRest)
    obtain ⟨m, inMetas, keyIs, rfl⟩ := mem_passed member
    have old : e.acct = d.c.acctOrEmpty m.key := (Prod.mk.inj same).2
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact old ▸ ok.owner.trans saw.program
    · exact size_eq (small d.fits inMetas) (old ▸ ok.size)
    · have h := ok.tag
      rw [old] at h
      exact h
    · have h := ok.dex
      rw [old, key] at h
      exact h
    · have h := ok.lamports
      rw [old] at h
      exact h
  · unfold Walk.rising at rising
    rw [Bool.and_eq_true] at rising
    have up := of_decide_eq_true rising.2
    have ids : (seenBy d).rest.map (walk len chk dec comp words cap mk).idOf =
        (d.passed Rec.Market.readBytes).map fun a => (marketAt d.c a.key).marketId := by
      have := congrArg (List.map fun p : Pubkey × ChainAcct => byteArrayReadU64 p.2.data Rec.Market.marketIdOff.toNat)
        rows
      rw [List.map_map, List.map_map] at this
      refine this.trans (List.map_congr_left fun a member => ?_)
      obtain ⟨m, -, -, rfl⟩ := mem_passed member
      rfl
    rw [ids, List.pairwise_map] at up
    exact List.pairwise_map.mpr up

/-- Pigeonhole: as many different things, and all of `B` among them, are the things of `B`. -/
theorem perm_of_subset {α : Type} [DecidableEq α] : ∀ {A B : List α}, B.Nodup → (∀ b ∈ B, b ∈ A) →
    A.length = B.length → A.Perm B
  | A, [], _, _, len => by rw [List.eq_nil_of_length_eq_zero len]
  | A, b :: B, distinct, inside, len => by
    rw [List.nodup_cons] at distinct
    have here := inside b (List.mem_cons_self ..)
    refine (List.perm_cons_erase here).trans (List.Perm.cons b (perm_of_subset distinct.2 (fun c m => ?_) ?_))
    · exact (List.mem_erase_of_ne fun eq : c = b => distinct.1 (eq ▸ m)).mpr (inside c (List.mem_cons_of_mem _ m))
    · rw [List.length_erase_of_mem here, len]
      rfl

theorem inUse_eq (t : ByteArray) (j : Nat) :
    (walk len chk dec comp words cap mk).inUse t j = ((positionIn t j).active != 0) := by
  rw [Percolator.Core.Proofs.Words.positionIn_eq]
  rfl

theorem recMarket_eq (t : ByteArray) (j : Nat) : byteArrayReadPubkey t ((walk len chk dec comp words cap mk).recAt j +
    (walk len chk dec comp words cap mk).table.key.toNat) = (positionIn t j).market := by
  rw [Percolator.Core.Proofs.Words.positionIn_eq]
  rfl

/-- The passed markets are those of the positions. -/
theorem markets_perm (wf : (walk len chk dec comp words cap mk).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words cap mk).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls) (sane : Sane d.c d.pid (d.key 0)) :
    ((d.passed Rec.Market.readBytes).map (·.key)).Perm ((positions d.c (d.key 1)).map (·.market)) := by
  obtain ⟨⟨-, pfl, -, -, -⟩, -⟩ := facts wf d ran
  obtain ⟨-, count, each⟩ := (walk len chk dec comp words cap mk).attempt_each wf d ran Rec.Market.readBytes
  obtain ⟨-, -, ids, names⟩ := sane.2.1 _ pfl
  refine perm_of_subset ?_ (fun k member => ?_) ?_
  · refine List.pairwise_map.mpr ((List.pairwise_map.mp ids).imp_of_mem fun {a b} ha hb other same => other ?_)
    rw [(names a ha).2.1, (names b hb).2.1, same]
  · obtain ⟨l, inMine, rfl⟩ := List.mem_map.mp member
    obtain ⟨listed, used⟩ := List.mem_filter.mp inMine
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp listed
    refine recMarket_eq (len := len) (chk := chk) (dec := dec) (comp := comp) (words := words) _ j ▸
      each j (List.mem_range.mp inside) ?_
    rw [inUse_eq]
    simpa using used
  · rw [List.length_map, List.length_map, count]
    unfold positions
    rw [← List.countP_eq_length_filter, List.countP_map]
    exact List.countP_congr fun j _ => by rw [inUse_eq]; simp

/-- Nothing but the portfolio and its markets changes, and of those only the data. -/
theorem only_these (wf : (walk len chk dec comp words cap mk).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words cap mk).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls) (ok : d.ok) :
    d.OnlyChanges (d.key 1 :: (d.passed Rec.Market.readBytes).map (·.key)) ∧
    (d.account 1 Rec.Portfolio.readBytes).OnlyDataChanges ∧
    ∀ m ∈ d.passed Rec.Market.readBytes, m.OnlyDataChanges := by
  obtain ⟨⟨-, -, there, -, -⟩, -⟩ := facts wf d ran
  obtain ⟨out, saw, -, evaluated, wrote, keys, -, -, -⟩ := (walk len chk dec comp words cap mk).attempt wf d ran
  obtain ⟨-, -, -, ps, head, outIs, psKeys, -⟩ := Walk.eval_passed evaluated
  have but : WroteBut d.c d.committed d.pid out [] := .of_agree wrote (fun _ _ => rfl) wrote.slot
  have key : d.key 1 = (seenBy d).key 1 := d.key_eq saw 1
  refine ⟨Attempt.onlyChanges but (fun p listed => ?_) (fun _ h => nomatch h), ?_, fun a member => ?_⟩
  · rw [outIs] at listed
    rcases List.mem_append.mp listed with inPs | last
    · refine List.mem_cons_of_mem _ ?_
      rw [keys, ← psKeys]
      exact List.mem_map.mpr ⟨p, inPs, rfl⟩
    · cases List.mem_singleton.mp last
      exact key ▸ List.mem_cons_self ..
  · refine Attempt.onlyData ok but (words := head) ?_ (fun h => nomatch h) there _
    rw [outIs, key]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · obtain ⟨v, new, lamports, -⟩ := (walk len chk dec comp words cap mk).attempt_passed wf d ran ok _ member
    refine ⟨lamports, by rw [new], ?_⟩
    rw [new]
    exact (Contract.metadata _ (fun _ => a.old) Pubkey.zero).2.2.2

/-! ### Only the state decides -/

theorem fold_same {α β σ ε : Type} {g : α → β} {f : σ → α → Except ε σ} (same : ∀ s a b, g a = g b → f s a = f s b) :
    ∀ {l l' : List α}, l.map g = l'.map g → ∀ s, l.foldlM f s = l'.foldlM f s
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: l, b :: l', h, s => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [List.foldlM_cons, List.foldlM_cons, same s a b h.1]
    exact congrArg _ (funext fun t => fold_same same h.2 t)

/-- `eval` after its checks: it depends on the portfolio and on what stands in the markets. -/
def afterChecks (w : Walk 2 len Rec.Market.size.toNat Rec.Leg.size.toNat UInt64 Seen Place Written) (slot : UInt64)
    (pfl : Pubkey) (t : ByteArray) (rest : List TrailEntry) : Except UInt64 (List (Pubkey × Contract.Words)) := do
  let a := byteArrayReadU64 t Rec.Portfolio.capitalOff.toNat
  let s ← rest.foldlM (w.lookOne t) (w.start a slot)
  let s ← (w.decide a s).eval
  let g ← rest.foldlM w.writeStep ⟨s, t, [], []⟩
  let sums ← w.sums.mapM fun off => do
    let v := ((List.range w.table.count.toNat).map fun j =>
      (byteArrayReadU64 g.table (w.recAt j + off.toNat)).toNat).sum
    if v < 2 ^ 64 then .ok (UInt64.ofNat v) else .error Err.arithmeticOverflow
  return g.passed ++ [(pfl, g.head ++ (w.finish a g.state sums).words)]

theorem afterChecks_same {w : Walk 2 len Rec.Market.size.toNat Rec.Leg.size.toNat UInt64 Seen Place Written} {slot :
    UInt64}
    {pfl : Pubkey} {t : ByteArray} {l l' : List TrailEntry}
    (h : l.map (fun e => (e.key, e.acct)) = l'.map fun e => (e.key, e.acct)) :
    afterChecks w slot pfl t l = afterChecks w slot pfl t l' := by
  have look : ∀ s, l.foldlM (w.lookOne t) s = l'.foldlM (w.lookOne t) s := fun s => fold_same (fun s a b eq => by
    obtain ⟨k, c⟩ := Prod.mk.inj eq
    unfold Walk.lookOne Walk.place Walk.idOf
    rw [k, c]) h s
  have write : ∀ s, l.foldlM w.writeStep s = l'.foldlM w.writeStep s := fun s => fold_same (fun s a b eq => by
    obtain ⟨k, c⟩ := Prod.mk.inj eq
    unfold Walk.writeStep Walk.place Walk.idOf
    rw [k, c]) h s
  unfold afterChecks
  simp only [look, write]

theorem eval_afterChecks {x : Query.Inputs (Fin 2)} {slot : UInt64} {o : List (Pubkey × Contract.Words)}
    (h : (walk len chk dec comp words cap mk).eval x slot = .ok o) :
    afterChecks (walk len chk dec comp words cap mk) slot (x.key 1) (x.acct 1).data x.rest = .ok o := by
  unfold Walk.eval at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨a, read, h⟩ := ok_bind h
  obtain ⟨-, rfl⟩ := read_ok (len := len) (chk := chk) (dec := dec) (comp := comp) (words := words) (cap := cap) (mk :=
      mk) read
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := ok_bind h
  split at h
  · cases h
  exact h

/-- What is written lies in the portfolio and the markets. -/
theorem out_keys {x : Query.Inputs (Fin 2)} {slot : UInt64} {o : List (Pubkey × Contract.Words)}
    (h : (walk len chk dec comp words cap mk).eval x slot = .ok o) :
    ∀ q ∈ o, q.1 ∈ x.key 1 :: x.rest.map (·.key) := by
  obtain ⟨-, -, -, ps, head, rfl, keys, -⟩ := Walk.eval_passed h
  intro q listed
  rcases List.mem_append.mp listed with inPs | last
  · exact List.mem_cons_of_mem _ (keys ▸ List.mem_map.mpr ⟨q, inPs, rfl⟩)
  · cases List.mem_singleton.mp last
    exact List.mem_cons_self ..

/-- Two successful calls on the same state leave the same. -/
theorem state_decides (wf : (walk len chk dec comp words cap mk).WellFormed) (d e : Attempt entry op 2)
    (rd : RanCalling ((walk len chk dec comp words cap mk).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
        d.calls)
    (re : RanCalling ((walk len chk dec comp words cap mk).entry getClockSlot) e.c e.metas e.sg e.ix e.pid e.committed
        e.calls)
    (sane : Sane d.c d.pid (d.key 0)) (sane' : Sane e.c e.pid (e.key 0)) (chain : e.c = d.c)
    (pfl : e.key 1 = d.key 1) (okd : d.ok) (oke : e.ok) :
    ∀ k, e.after.acctOrEmpty k = d.after.acctOrEmpty k := by
  obtain ⟨fd, -⟩ := facts wf d rd
  obtain ⟨fe, -⟩ := facts wf e re
  have perm := (markets_perm wf e re sane').trans (chain ▸ pfl ▸ (markets_perm wf d rd sane).symm)
  have keys : (e.passed Rec.Market.readBytes).map (·.key) = (d.passed Rec.Market.readBytes).map (·.key) := by
    refine List.Perm.eq_of_pairwise (le := fun a b =>
        (marketAt d.c a).marketId.toNat < (marketAt d.c b).marketId.toNat)
      (fun a b _ _ h h' => absurd h (Nat.lt_asymm h')) ?_ ?_ perm
    · exact List.pairwise_map.mpr (chain ▸ List.pairwise_map.mp fe.rising)
    · exact List.pairwise_map.mpr (List.pairwise_map.mp fd.rising)
  obtain ⟨o, sd, -, evd, wd, kd, -⟩ := (walk len chk dec comp words cap mk).attempt wf d rd
  obtain ⟨p, se, -, eve, we, ke, -⟩ := (walk len chk dec comp words cap mk).attempt wf e re
  have row (f : Attempt entry op 2) : (seenBy f).rest.map (fun e => (e.key, e.acct)) =
      ((f.passed Rec.Market.readBytes).map (·.key)).map fun k => (k, f.c.acctOrEmpty k) := by
    refine (f.trailing_passed Rec.Market.readBytes).trans ?_
    rw [List.map_map]
    refine List.map_congr_left fun a m => ?_
    obtain ⟨m, -, -, rfl⟩ := mem_passed m
    rfl
  have same : p = o := by
    have hd := eval_afterChecks evd
    have he := eval_afterChecks eve
    rw [sd.acct, ← d.key_eq sd, afterChecks_same (row d |>.trans (by rw [← keys, ← chain]) |>.trans (row e).symm)]
      at hd
    rw [se.acct, ← e.key_eq se, pfl, show e.c.slot = d.c.slot by rw [chain],
      show e.c.acctOrEmpty (d.key 1) = d.c.acctOrEmpty (d.key 1) by rw [chain]] at he
    exact Except.ok.inj (he.symm.trans hd)
  subst same
  -- each account ends as the words say, or as it was
  have outcome {f : Attempt entry op 2} (h : Facts f) (ok : f.ok) (saw : Saw (seenBy f) f.c f.metas f.sg f.ix f.pid)
      (ev : (walk len chk dec comp words cap mk).eval (seenBy f) f.c.slot = .ok p)
      (ks : (f.passed Rec.Market.readBytes).map (·.key) = (seenBy f).rest.map (·.key))
      (wrote : Wrote f.c f.committed f.pid p) (k : Pubkey) :
      (∀ q ∈ p, q.1 = k → f.after.acctOrEmpty k =
        { f.c.acctOrEmpty k with data := afterWrites (f.c.acctOrEmpty k) q.2 }) ∧
      (k ∉ p.map Prod.fst → f.after.acctOrEmpty k = f.c.acctOrEmpty k) := by
    refine ⟨fun q listed eq => ?_, fun out => ?_⟩
    · subst eq
      have there : (f.c.acctOrEmpty q.1).lamports ≠ 0 := by
        have inside := out_keys ev q listed
        rw [← ks, ← f.key_eq saw] at inside
        rcases List.mem_cons.mp inside with here | later
        · exact here ▸ h.pflThere
        · obtain ⟨a, m, eq⟩ := List.mem_map.mp later
          have there := (h.market a m).2
          obtain ⟨m, -, -, rfl⟩ := mem_passed m
          exact eq ▸ there
      have now : f.committed.acctOrEmpty q.1 =
          { f.c.acctOrEmpty q.1 with data := afterWrites (f.c.acctOrEmpty q.1) q.2 } := by
        cases get : f.c.accts q.1 with
        | none => exact absurd (by simp [Chain.acctOrEmpty, get]) there
        | some a =>
          have written := wrote.written _ listed a get
          simp only [Chain.acctOrEmpty, get, written]
      rw [f.after_acct ok (.inl (by rw [now]; exact there)), now]
    · exact (f.after_acct ok (.inr (wrote.others k out))).trans (wrote.others k out)
  intro k
  have oe := outcome fe oke se eve (ke _) we k
  have od := outcome fd okd sd evd (kd _) wd k
  by_cases inside : k ∈ p.map Prod.fst
  · obtain ⟨q, listed, eq⟩ := List.mem_map.mp inside
    rw [oe.1 q listed eq, od.1 q listed eq, chain]
  · rw [oe.2 inside, od.2 inside, chain]

end Percolator.Core.Proofs.PortfolioAttempt
