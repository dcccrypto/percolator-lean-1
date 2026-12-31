import Percolator.Core.Proofs.PortfolioPasses
import Percolator.Core.Proofs.ClearPositionPromises

/-!
# The refresh and mode 0 work

`Ready` says what the accounts of the call must be. Then every check passes, both passes run to the end, and the call
succeeds if the decision between them does.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioWorks

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl.Portfolio
open Percolator.Core.Audit (positionIn)
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.PortfolioAttempt Percolator.Core.Proofs.PortfolioBooked
open Percolator.Core.Proofs.PortfolioLegs Percolator.Core.Proofs.PortfolioTable Percolator.Core.Proofs.PortfolioRoom
open Percolator.Core.Proofs.PortfolioPasses
open Percolator.Core.Proofs.ClearPosition (one_place mem_positions)
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written place seen)

/-! ### Any walk whose steps succeed -/

theorem bind_ok {α β : Type} {a : Except UInt64 α} {f : α → Except UInt64 β} {v : α} (h : a = .ok v) :
    (a >>= f) = f v := by
  rw [h]
  rfl

theorem forM_ok {α : Type} {f : α → Except UInt64 Unit} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok ()) →
    l.forM f = .ok ()
  | [], _ => rfl
  | b :: l, h => by
    change (f b >>= fun _ => l.forM f) = _
    rw [h b (List.mem_cons_self ..)]
    exact forM_ok fun a m => h a (List.mem_cons_of_mem _ m)

theorem mapM_ok {α β : Type} {f : α → Except UInt64 β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) →
    ∃ bs, l.mapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, first⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, rest⟩ := mapM_ok fun a m => h a (List.mem_cons_of_mem _ m)
    refine ⟨b :: bs, ?_⟩
    rw [List.mapM_cons, first]
    change (l.mapM f >>= _) = _
    rw [rest]
    rfl

theorem eval_ok {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} (w : Walk n len la lr α γ δ ρ)
    {x : Query.Inputs (Fin n)} {slot : UInt64} {a : α} {s1 s2 : State} {g : Walk.Done}
    (data : len.toNat ≤ x.ix.size)
    (read : (guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x = .ok a)
    (few : x.rest.length ≤ w.max.toNat)
    (count : x.rest.length = (List.range w.table.count.toNat).countP (w.inUse (x.acct w.table.acc).data))
    (admits : ∀ e ∈ x.rest, w.admit x e = .ok ()) (rising : w.rising x.rest = true)
    (looked : x.rest.foldlM (w.lookOne (x.acct w.table.acc).data) (w.start a slot) = .ok s1)
    (decided : (w.decide a s1).eval = .ok s2)
    (written : x.rest.foldlM w.writeStep ⟨s2, (x.acct w.table.acc).data, [], []⟩ = .ok g)
    (sums : ∀ off ∈ w.sums, ((List.range w.table.count.toNat).map fun j =>
      (byteArrayReadU64 g.table (w.recAt j + off.toNat)).toNat).sum < 2 ^ 64) :
    ∃ out, w.eval x slot = .ok out := by
  obtain ⟨vs, all⟩ := mapM_ok (l := w.sums) (f := fun off =>
    let v := ((List.range w.table.count.toNat).map fun j =>
      (byteArrayReadU64 g.table (w.recAt j + off.toNat)).toNat).sum
    if v < 2 ^ 64 then .ok (UInt64.ofNat v) else .error Err.arithmeticOverflow) fun off m => by
      dsimp only
      rw [ite_eq_left (sums off m)]
      exact ⟨_, rfl⟩
  have admitted := forM_ok admits
  unfold Walk.eval
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr data), bind_ok read]
  rw [ite_eq_right (Nat.not_lt.mpr few), ite_eq_right (not_not_intro count), bind_ok admitted]
  rw [rising, ite_eq_right (by decide), bind_ok looked, bind_ok decided, bind_ok written, bind_ok all]
  exact ⟨_, rfl⟩

/-! ### The accounts of the call -/

variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}
  {cap : State → UInt64} {marks : State → Bool}
  {entry : Ptr → SolanaM Unit} {op : UInt8}

/-- What the accounts of the call must be. -/
structure Ready (d : Attempt entry op 2) : Prop where
  sane : Sane d.c d.pid (d.key 0)
  dex : DexOf d.c d.pid (d.key 0)
  dexThere : (d.c.acctOrEmpty (d.key 0)).lamports ≠ 0
  pfl : PortfolioOf d.c d.pid (d.key 0) (d.key 1)
  pflWritable : metaIsWritable d.metas (d.key 1) = true
  /-- The passed markets are those of the positions, in ascending number. -/
  markets : ((d.passed Rec.Market.readBytes).map (·.key)).Perm ((positions d.c (d.key 1)).map (·.market))
  rising : ((d.passed Rec.Market.readBytes).map fun a => (marketAt d.c a.key).marketId.toNat).Pairwise (· < ·)
  marketWritable : ∀ a ∈ d.passed Rec.Market.readBytes, a.writable
  /-- No market has the number 0. -/
  number : ∀ a ∈ d.passed Rec.Market.readBytes, (marketAt d.c a.key).marketId ≠ 0

section
variable {d : Attempt entry op 2} (h : Ready d)
include h

theorem Ready.each {l : Rec.Leg} (m : l ∈ positions d.c (d.key 1)) :
    MarketOf d.c d.pid (d.key 0) l.market ∧ l.marketId = (marketAt d.c l.market).marketId :=
  have e := (h.sane.2.1 _ h.pfl).2.2.2 l m
  ⟨e.1, e.2.1⟩

theorem Ready.market {k : Pubkey} (m : k ∈ (d.passed Rec.Market.readBytes).map (·.key)) :
    MarketOf d.c d.pid (d.key 0) k := by
  obtain ⟨l, member, rfl⟩ := List.mem_map.mp (h.markets.mem_iff.mp m)
  exact (h.each member).1

theorem Ready.once : Once (tableOf d) := by
  intro i hi k hk ui uk same
  refine one_place (h.sane.2.1 _ h.pfl).2.2.1 hi hk ui uk ?_
  rcases same with same | same
  · exact same
  · rw [(h.each (mem_positions.mpr ⟨i, hi, rfl, ui⟩)).2, (h.each (mem_positions.mpr ⟨k, hk, rfl, uk⟩)).2]
    exact congrArg (fun k => (marketAt d.c k).marketId) same

theorem Ready.keysOnce : ((d.passed Rec.Market.readBytes).map (·.key)).Nodup := by
  refine h.markets.nodup_iff.mpr (List.pairwise_map.mpr ?_)
  refine (List.pairwise_map.mp (h.sane.2.1 _ h.pfl).2.2.1).imp_of_mem fun {a b} ha hb other same => other ?_
  rw [(h.each ha).2, (h.each hb).2, same]

theorem Ready.apart : d.key 0 ≠ d.key 1 := fun e => by
  have a := h.dex.2.1
  rw [e] at a
  exact absurd (a.symm.trans h.pfl.2.1) (by decide)

omit h in
theorem metas_keys : d.metas.map TxAccMeta.key = d.key 0 :: d.key 1 :: (d.passed Rec.Market.readBytes).map (·.key) := by
  obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
  match metas, enough with
  | a :: b :: rest, _ =>
    unfold Attempt.passed
    simp only [List.drop_succ_cons, List.drop_zero, List.map_map]
    rfl

theorem Ready.distinct : (d.metas.map TxAccMeta.key).Nodup := by
  rw [metas_keys, List.nodup_cons, List.nodup_cons, List.mem_cons]
  refine ⟨fun m => ?_, fun m => ?_, h.keysOnce⟩
  · rcases m with e | m
    · exact h.apart e
    · exact absurd (h.dex.2.1.symm.trans (h.market m).2.1) (by decide)
  · exact absurd (h.pfl.2.1.symm.trans (h.market m).2.1) (by decide)

/-- An entry that the walk sees. -/
theorem Ready.sees {e : TrailEntry} (m : e ∈ (seenBy d).rest) :
    e.key ∈ (d.passed Rec.Market.readBytes).map (·.key) ∧ e.acct = d.c.acctOrEmpty e.key ∧
    e.writable = metaIsWritable d.metas e.key ∧ e.dup = false := by
  have listed : (e.key, e.acct) ∈ (d.passed Rec.Market.readBytes).map fun a => (a.key, a.old) := by
    rw [← d.trailing_passed Rec.Market.readBytes]
    exact List.mem_map.mpr ⟨e, m, rfl⟩
  obtain ⟨a, member, same⟩ := List.mem_map.mp listed
  obtain ⟨j, -, rfl⟩ := mem_trailingEntries m
  refine ⟨List.mem_map.mpr ⟨a, member, congrArg Prod.fst same⟩, rfl, rfl, ?_⟩
  refine decide_eq_false fun again => ?_
  obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp again
  rw [List.length_map, List.length_take] at lt
  rw [List.getElem_map, List.getElem_take] at eq
  have p := List.pairwise_iff_getElem.mp h.distinct i j.val (by rw [List.length_map]; omega)
    (by rw [List.length_map]; exact j.isLt) (by omega)
  rw [List.getElem_map, List.getElem_map] at p
  exact p eq

omit h in
theorem rest_keys : (seenBy d).rest.map (·.key) = (d.passed Rec.Market.readBytes).map (·.key) := by
  have := congrArg (List.map Prod.fst) (d.trailing_passed Rec.Market.readBytes)
  rwa [List.map_map, List.map_map] at this

theorem Ready.names {e : TrailEntry} (m : e ∈ (seenBy d).rest) :
    Names (tableOf d) e (recordOf (tableOf d) e.key) := by
  obtain ⟨key, acct, -⟩ := h.sees m
  obtain ⟨l, member, market⟩ := List.mem_map.mp (h.markets.mem_iff.mp key)
  obtain ⟨-, id⟩ := h.each member
  obtain ⟨j, hj, rfl, used⟩ := mem_positions.mp member
  have distinct := h.markets.nodup_iff.mp h.keysOnce
  have found : recordOf (tableOf d) e.key = j := by
    refine recordOf_eq ?_ hj (by simpa using used) market
    refine (List.Perm.nodup_iff (.of_eq ?_)).mpr distinct
    unfold positions
    rw [List.filter_map, List.map_map]
    refine congrArg (List.map _) (List.filter_congr fun i _ => ?_)
    simp only [Function.comp_apply, bne, decide_not]
    rfl
  rw [found]
  refine ⟨hj, used, ?_, market⟩
  rw [id, market, acct]
  rfl

theorem Ready.covers {k : Nat} (hk : k < 8) (used : (positionIn (tableOf d) k).active ≠ 0) :
    ∃ e ∈ (seenBy d).rest, (positionIn (tableOf d) k).market = e.key := by
  have m := h.markets.mem_iff.mpr (List.mem_map.mpr ⟨_, mem_positions.mpr ⟨k, hk, rfl, used⟩, rfl⟩)
  rw [← rest_keys] at m
  obtain ⟨e, m, same⟩ := List.mem_map.mp m
  exact ⟨e, m, same.symm⟩

theorem Ready.admits {e : TrailEntry} (m : e ∈ (seenBy d).rest) :
    (walk len chk dec comp words cap (markIf marks)).admit (seenBy d) e = .ok () := by
  obtain ⟨key, acct, wr, dup⟩ := h.sees m
  obtain ⟨owner, size, magic, dex⟩ := h.market key
  obtain ⟨a, member, isKey⟩ := List.mem_map.mp key
  have writable := h.marketWritable a member
  obtain ⟨t, -, -, rfl⟩ := mem_passed member
  have sat : (walk len chk dec comp words cap (markIf marks)).passed.Sat ((seenBy d).extend e) none := {
    writable := fun _ => wr.trans (isKey ▸ writable)
    signer := fun no => nomatch no
    owner := by
      change e.acct.owner = d.pid
      rw [acct]
      exact owner
    minSize := fun _ => by
      change Rec.Market.size ≤ UInt64.ofNat e.acct.data.size
      rw [acct, size, UInt64.ofNat_toNat]
      exact UInt64.le_refl _
    magic := fun _ _ no => nomatch no
    tag := fun off v some => by
      cases some
      change byteArrayReadU32 e.acct.data _ = _
      rw [acct]
      exact magic
    lamports := fun _ => by
      change e.acct.lamports ≠ 0
      rw [acct]
      exact h.sane.2.2.2 _ (.inr (.inl (h.market key)))
    exactSize := fun n some => by
      cases some
      change UInt64.ofNat e.acct.data.size = Rec.Market.size
      rw [acct, size, UInt64.ofNat_toNat] }
  have check := (AccountSpec.check_eval_ok_iff (l := len.toNat) none (walk len chk dec comp words cap (markIf
      marks)).passed _).mpr sat
  have back : byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat = (seenBy d).key 0 := by
    rw [acct]
    exact dex
  unfold Walk.admit
  rw [dup, check]
  simp only [Bool.false_eq_true, ↓reduceIte, back, bne_self_eq_false, List.forIn_cons, List.forIn_nil]
  rfl

theorem Ready.up : (walk len chk dec comp words cap (markIf marks)).rising (seenBy d).rest = true := by
  have ids : (seenBy d).rest.map (walk len chk dec comp words cap (markIf marks)).idOf =
      (d.passed Rec.Market.readBytes).map fun a => (marketAt d.c a.key).marketId := by
    have := congrArg (List.map fun k : Pubkey => (marketAt d.c k).marketId) (rest_keys (d := d))
    rw [List.map_map, List.map_map] at this
    refine Eq.trans (List.map_congr_left fun e m => ?_) this
    obtain ⟨-, acct, -⟩ := h.sees m
    unfold Walk.idOf
    rw [acct]
    rfl
  unfold Walk.rising
  dsimp only
  rw [ids, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun v m => ?_, decide_eq_true ?_⟩
  · obtain ⟨a, member, rfl⟩ := List.mem_map.mp m
    exact bne_iff_ne.mpr (h.number a member)
  · exact List.pairwise_map.mpr (List.pairwise_map.mp h.rising)

theorem Ready.count : (seenBy d).rest.length = (List.range (walk len chk dec comp words cap (markIf
    marks)).table.count.toNat).countP
    ((walk len chk dec comp words cap (markIf marks)).inUse (tableOf d)) := by
  have a := congrArg List.length (rest_keys (d := d))
  rw [List.length_map, h.markets.length_eq, List.length_map] at a
  rw [a]
  unfold positions
  rw [← List.countP_eq_length_filter, List.countP_map]
  exact List.countP_congr fun j _ => by rw [inUse_eq]; simp

theorem Ready.reads (data : chk.eval (seenBy d) = .ok ()) :
    (guardedRead (walk len chk dec comp words cap (markIf marks)).specs Err.invalidAccountData (walk len chk dec comp
        words cap (markIf marks)).distinct
      (walk len chk dec comp words cap (markIf marks)).read).eval (seenBy d) =
        .ok (byteArrayReadU64 (tableOf d) Rec.Portfolio.capitalOff.toNat) := by
  refine (guardedRead_eval_ok_iff ..).mpr ⟨fun p m => ?_,
    fun p (m : p ∈ []) => absurd m List.not_mem_nil, ?_⟩
  · rcases List.mem_cons.mp m with rfl | m
    · exact {
        writable := fun no => nomatch no
        signer := fun no => nomatch no
        owner := h.dex.1
        minSize := fun _ => by
          change Rec.Dex.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key 0)).data.size
          rw [h.dex.2.1, UInt64.ofNat_toNat]
          exact UInt64.le_refl _
        magic := fun _ _ no => nomatch no
        tag := fun off v some => by
          cases some
          exact h.dex.2.2
        lamports := fun _ => h.dexThere
        exactSize := fun n some => by
          cases some
          change UInt64.ofNat (d.c.acctOrEmpty (d.key 0)).data.size = Rec.Dex.size
          rw [h.dex.2.1, UInt64.ofNat_toNat] }
    · cases List.mem_singleton.mp m
      exact {
        writable := fun _ => h.pflWritable
        signer := fun no => nomatch no
        owner := h.pfl.1
        minSize := fun _ => by
          change Rec.Portfolio.accountSize ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key 1)).data.size
          rw [h.pfl.2.1, UInt64.ofNat_toNat]
          exact UInt64.le_refl _
        magic := fun _ _ no => nomatch no
        tag := fun off v some => by
          cases some
          exact h.pfl.2.2.1
        lamports := fun _ => h.sane.2.2.2 _ (.inr (.inr h.pfl))
        exactSize := fun n some => by
          cases some
          change UInt64.ofNat (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Portfolio.accountSize
          rw [h.pfl.2.1, UInt64.ofNat_toNat] }
  · have same : byteArrayReadPubkey ((seenBy d).acct 1).data Rec.Portfolio.dexOff.toNat = (seenBy d).key 0 :=
      h.pfl.2.2.2
    simp only [query_bind]
    refine ⟨_, rfl, (), ?_, (), data, rfl⟩
    simp only [Query.check]
    split
    · rfl
    · next no => exact absurd (decide_eq_true same) no

/-! ### The whole call -/

/-- The free money after the first pass. -/
abbrev freeIn (d : Attempt entry op 2) : Nat :=
  freeOf (byteArrayReadU64 (tableOf d) Rec.Portfolio.capitalOff.toNat) (mine d)

omit h in
theorem mine_eq : (seenBy d).rest.map (entryPosition (tableOf d) d.c.slot) = mine d := by
  have := congrArg (List.map fun p : Pubkey × ChainAcct => positionAt (tableOf d) d.c.slot p.1 p.2)
    (d.trailing_passed Rec.Market.readBytes)
  rwa [List.map_map, List.map_map] at this

/-- **A ready call succeeds**, if its decision between the passes does, and if each turn can be computed from the free
    money that the turns before left. -/
theorem Ready.works {last : PortfolioWritten.Last} {tally : PortfolioBooked.Tally} (one : Turn comp cap last tally)
    (shrinks : Shrinks last) (wf : (walk len chk dec comp words cap (markIf marks)).WellFormed)
    (runs : entry ACC_MEM_LO d.start = (walk len chk dec comp words cap (markIf marks)).entry getClockSlot ACC_MEM_LO
        d.start)
    (length : len.toNat ≤ d.ix.size) (data : chk.eval (seenBy d) = .ok ())
    (room : ∀ e ∈ (seenBy d).rest, ∀ slot, Room (entryPosition (tableOf d) slot e)) (small : freeIn d < 2 ^ 64)
    (decides : ∀ s : State, s.d = d.c.slot → s.a.toNat = freeIn d →
      s.b.toNat = min (2 ^ 64 - 1) (total debtOf (mine d)) → ∃ s', (dec s).eval = .ok s' ∧ s'.a = s.a ∧ s'.d = s.d)
    (computes : ∀ pre e post, (seenBy d).rest = pre ++ e :: post → ∀ s : State, s.d = d.c.slot →
      s.a.toNat = freeIn d - total debtOf (pre.map (entryPosition (tableOf d) d.c.slot)) →
      ∃ v, (comp s (seenAt (tableOf d) e.key e.acct) (placeAt (tableOf d) (recordOf (tableOf d) e.key))).eval =
        .ok v) : d.ok := by
  have once := h.once
  have size : (tableOf d).size = 904 := h.pfl.2.1
  have keys : ((seenBy d).rest.map (·.key)).Nodup := rest_keys (d := d) ▸ h.keysOnce
  -- the first pass
  obtain ⟨s1, looked⟩ := looks_fit (len := len) (chk := chk) (dec := dec) (comp := comp) (words := words)
    (t := tableOf d) (slot := d.c.slot) (es := (seenBy d).rest)
    (s := ⟨byteArrayReadU64 (tableOf d) Rec.Portfolio.capitalOff.toNat, 0, 0, d.c.slot⟩) rfl
    (fun e m => ⟨place_works once (h.names m), room e m _⟩) (by rw [mine_eq]; exact small)
  obtain ⟨-, now, r, settled⟩ := looks (fun e m j placed => by
    exact Except.ok.inj ((place_works once (h.names m)).symm.trans placed)) looked
  dsimp only at now settled
  have list := mine_eq (d := d)
  unfold entryPosition at list
  rw [list] at settled
  obtain ⟨free, same, each⟩ := settleAll_exact settled
  have debt := settleAll_debts settled
  have all : debts r = total debtOf (mine d) := by
    have := total_eq (f := (·.debt.toNat)) (g := debtOf) same (fun i hi => (each i hi).1) (mine d).length
    rwa [List.take_length, ← same, List.take_length] at this
  dsimp only at free debt
  rw [all, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at debt
  -- the decision and the second pass
  obtain ⟨s2, decided, sameA, sameD⟩ := decides s1 now free debt
  obtain ⟨g, written⟩ := writes_fit (len := len) (chk := chk) (dec := dec) (words := words) one once (seenBy d).rest
    ⟨s2, tableOf d, [], []⟩ size (sameD.trans now) (fun k _ used => ⟨used, rfl, rfl⟩) keys
    (fun e m => ⟨h.names m, rfl⟩) (fun pre e post split s isNow isFree => computes pre e post split s isNow (by
      rw [isFree]
      dsimp only
      rw [sameA, free]
      rfl))
  have records := sums_fit one shrinks once (g := ⟨s2, tableOf d, [], []⟩) rfl size keys (h.sane.2.1 _ h.pfl).2.1
    (fun e m => ⟨h.names m, room e m⟩) (fun k hk used => h.covers hk used) written
  have sums : ∀ off ∈ (walk len chk dec comp words cap (markIf marks)).sums,
      ((List.range (walk len chk dec comp words cap (markIf marks)).table.count.toNat).map fun j =>
        (byteArrayReadU64 g.table ((walk len chk dec comp words cap (markIf marks)).recAt j + off.toNat)).toNat).sum < 2
            ^ 64 := by
    have value {off : UInt64} {f : Rec.Leg → UInt64} (at_ : ∀ j, byteArrayReadU64 g.table
        ((walk len chk dec comp words cap (markIf marks)).recAt j + off.toNat) = f (positionIn g.table j))
        (fits : ∀ k < 8, (f (positionIn g.table k)).toNat ≤ marginMost) :
        ((List.range (walk len chk dec comp words cap (markIf marks)).table.count.toNat).map fun j =>
          (byteArrayReadU64 g.table ((walk len chk dec comp words cap (markIf marks)).recAt j + off.toNat)).toNat).sum <
              2 ^ 64 := by
      refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (summed_fits fits)
      exact congrArg List.sum (List.map_congr_left fun j _ => by rw [at_])
    intro off m
    change off ∈ [Rec.Leg.lockedMmOff, Rec.Leg.cachedMmOff, Rec.Leg.cachedImOff] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact value (f := (·.lockedMm)) (fun j => by rw [Words.positionIn_eq]; rfl) fun k hk => (records k hk).1
    · exact value (f := (·.cachedMm)) (fun j => by rw [Words.positionIn_eq]; rfl) fun k hk => (records k hk).2.1
    · exact value (f := (·.cachedIm)) (fun j => by rw [Words.positionIn_eq]; rfl) fun k hk => (records k hk).2.2
  have count := h.count (len := len) (chk := chk) (dec := dec) (comp := comp) (words := words) (cap := cap) (marks :=
      marks)
  have few : (seenBy d).rest.length ≤ (walk len chk dec comp words cap (markIf marks)).max.toNat := by
    rw [count]
    exact Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)
  obtain ⟨out, evaluated⟩ := eval_ok (walk len chk dec comp words cap (markIf marks)) (x := seenBy d) (slot :=
      d.c.slot) length
    (h.reads data) few count (fun e m => h.admits m) h.up looked decided written sums
  refine (walk len chk dec comp words cap (markIf marks)).attempt_ok wf d runs ?_ evaluated
  rw [List.map_take]
  exact h.distinct.sublist (List.take_sublist ..)

end

end Percolator.Core.Proofs.PortfolioWorks
