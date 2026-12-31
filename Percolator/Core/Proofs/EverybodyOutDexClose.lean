import Percolator.Core.Proofs.EverybodyOutDexSettle

/-! # A whole DEX closes: every holder's positions are closed

Step 2 of `EverybodyOutDex.lean` (percolator-lean#442). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOutDex
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exit
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Proofs.Exit (writable)
open Percolator.Core.Audit.Exact
open ConstructiveChainAuto

/-! #### The calls, one after the other -/

private theorem clear_one {c : Chain} {pid dex vault p mkt : Pubkey} (h : Proofs.Exit.Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN)
    (legs : Proofs.Exit.Legs c p) {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt)
    (open_ : l.side ≠ SIDE_FLAT) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Proofs.Exit.Holder c' pid dex vault p ∧
      Way c c' pid dex [p] ∧ Proofs.Exit.Legs c' p ∧ Headline.money c' p = Headline.money c p ∧
      (∀ x ∈ positions c' p, x.market ≠ mkt → x ∈ positions c p) ∧
      (∀ x ∈ positions c' p, x.market = mkt → x.side = SIDE_FLAT) ∧
      (∀ x ∈ positions c' p, ∃ y ∈ positions c p, y.market = x.market) ∧
      ∀ m, MarketOf c pid dex m → (marketAt c' m).status = (marketAt c m).status ∧
        (∀ side, index (marketAt c' m) side = index (marketAt c m) side) ∧
        (marketAt c' m).totalPosPnl = (marketAt c m).totalPosPnl ∧
        (marketAt c' m).realizedPool = (marketAt c m).realizedPool ∧ gainKept c' m p = gainKept c m p ∧
        (marketAt c' m).windDownSlot = (marketAt c m).windDownSlot := by
  have different : mkt ≠ p := fun e => absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
  have nodup : ([writable mkt, writable p].map TxAccMeta.key).Nodup := by
    simp [writable, different]
  have fits : AgaveTxBounds c [writable mkt, writable p] [] ⟨#[IxOp.clearDeadLeg]⟩ :=
    LocalTxSetup.bounds (progId := pid) ⟨fun _ _ => h.ready.sizes _, by
      change 2 ≤ MAX_TX_ACCOUNTS
      decide, by
      change 1 ≤ PACKET_DATA_SIZE
      decide, nodup⟩
  have entry : l.entryK = index (marketAt c mkt) l.side := here ▸ (legs l inside).2 open_
  let r : Audit.ClearPosition.Call :=
    { c := c, pid := pid, sg := [], ix := ⟨#[IxOp.clearDeadLeg]⟩, metas := [writable mkt, writable p],
      cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := Nat.le_refl _, fits := fits,
      opcode := by
        change (0 : UInt64).toNat < 1 ∧ byteArrayRead ⟨#[IxOp.clearDeadLeg]⟩ 0 = IxOp.clearDeadLeg
        decide,
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have dexIs : r.dex = dex := h.is.2.2.2
  have saneNow : Sane r.c r.pid r.dex := dexIs ▸ h.ready.sane
  have w0 : metaIsWritable [writable mkt, writable p] mkt = true := by simp [metaIsWritable, writable]
  have w1 : metaIsWritable [writable mkt, writable p] p = true := by simp [metaIsWritable, writable]
  have ok : r.ok := Proofs.ClearPosition.itWorks r l vault rfl w0 w1 saneNow (dexIs ▸ h.ready.backed) (dexIs ▸ h.is)
    ⟨rfl, dexIs ▸ is, inside, here, open_, entry, .inl winding⟩
  have done : r.Happened := ⟨ok, saneNow⟩
  obtain ⟨⟨l', -, ownMoney, -⟩, market', portfolio', -, -, rest, sane⟩ :=
    Proofs.ClearPosition.closesOnePosition r done
  have booked := Proofs.ClearPosition.moneyIsThere r done
  have counts : ExactCounts r.after pid r.dex := Proofs.Exact.clear_keeps r done (dexIs ▸ h.ready.exact)
  have holder : Proofs.Exit.Holder r.c r.pid r.dex vault r.pfl.key := dexIs.symm ▸ h
  have isR : MarketOf r.c r.pid r.dex r.mkt.key := dexIs.symm ▸ is
  have books := clear_market r done holder isR
  have legsNow := clear_positions r done holder isR
  rw [dexIs] at market' portfolio' sane counts
  have outside : ∀ k ∉ [mkt, p], r.after.acctOrEmpty k = c.acctOrEmpty k := fun k no =>
    r.after_of_onlyChanges ok rest no
  have marketIff : ∀ k, MarketOf r.after pid dex k ↔ MarketOf c pid dex k := fun k => by
    by_cases mine : k ∈ [mkt, p]
    · rcases List.mem_cons.mp mine with rfl | mine
      · exact ⟨fun _ => is, fun _ => market'⟩
      · have eq : k = p := List.mem_singleton.mp mine
        refine ⟨fun m => ?_, fun m => ?_⟩
        · exact absurd (m.2.1.symm.trans (show (r.after.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat from
            eq ▸ portfolio'.2.1)) (by decide)
        · exact absurd (m.2.1.symm.trans (eq ▸ h.is.2.1 : (c.acctOrEmpty k).data.size = _)) (by decide)
    · unfold MarketOf marketAt
      rw [outside k mine]
  have portfolioIff : ∀ k, PortfolioOf r.after pid dex k ↔ PortfolioOf c pid dex k := fun k => by
    by_cases mine : k ∈ [mkt, p]
    · rcases List.mem_cons.mp mine with first | mine
      · refine ⟨fun x => ?_, fun x => ?_⟩
        · exact absurd (x.2.1.symm.trans (show (r.after.acctOrEmpty k).data.size = Rec.Market.size.toNat from
            first ▸ market'.2.1)) (by decide)
        · exact absurd (x.2.1.symm.trans (first ▸ is.2.1 : (c.acctOrEmpty k).data.size = _)) (by decide)
      · have eq : k = p := List.mem_singleton.mp mine
        exact ⟨fun _ => eq ▸ h.is, fun _ => eq ▸ portfolio'⟩
    · unfold PortfolioOf portfolioAt
      rw [outside k mine]
  have notVault : vault ∉ [mkt, p] := fun m => by
    have size := h.ready.token
    rcases List.mem_cons.mp m with first | m
    · exact absurd (size.symm.trans (first ▸ is.2.1 : (c.acctOrEmpty vault).data.size = _)) (by decide)
    · exact absurd (size.symm.trans (List.mem_singleton.mp m ▸ h.is.2.1 :
        (c.acctOrEmpty vault).data.size = _)) (by decide)
  have ready : Proofs.Exit.Ready r.after pid dex vault := by
    refine h.ready.step (mine := [mkt, p]) (by simp [different]) (fun k m => ?_)
      outside (fun k m => ?_) sane counts (booked dex vault notVault)
    · rcases List.mem_cons.mp m with first | m
      · exact .inl (first ▸ is)
      · exact .inr (List.mem_singleton.mp m ▸ h.is)
    · rcases List.mem_cons.mp m with first | m
      · subst first
        exact ((marketIff k).mpr is).2.1.trans is.2.1.symm
      · have eq : k = p := List.mem_singleton.mp m
        subst eq
        exact ((portfolioIff k).mpr h.is).2.1.trans h.is.2.1.symm
  have dexSame : r.after.acctOrEmpty dex = c.acctOrEmpty dex := by
    refine outside dex fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · exact absurd (h.there.2.1.symm.trans (first ▸ is.2.1)) (by decide)
    · exact absurd (h.there.2.1.symm.trans (List.mem_singleton.mp m ▸ h.is.2.1)) (by decide)
  have thereNow : DexOf r.after pid dex := by
    have there := h.there
    unfold DexOf at there ⊢
    rw [dexSame]
    exact there
  have holderNow : Proofs.Exit.Holder r.after pid dex vault p :=
    ⟨ready, (portfolioIff p).mpr h.is, thereNow, dexSame ▸ h.lives, fun _ x => numbered ready.sane x⟩
  have way : Way c r.after pid dex [p] := by
    refine ⟨Proofs.Exit.slot_after r ok, marketIff, portfolioIff, fun k m q => ?_, fun k q no => ?_, fun k q => ?_⟩
    · refine outside k fun inside => ?_
      rcases List.mem_cons.mp inside with first | inside
      · exact m (first ▸ is)
      · exact q (List.mem_singleton.mp inside ▸ h.is)
    · refine outside k fun inside => ?_
      rcases List.mem_cons.mp inside with first | inside
      · exact absurd (q.2.1.symm.trans (first ▸ is.2.1)) (by decide)
      · exact no inside
    · by_cases same : k = p
      · rw [same]
        exact (congrArg (·.owner) ownMoney.2.1 :)
      · unfold portfolioAt
        rw [outside k fun inside => ?_]
        rcases List.mem_cons.mp inside with first | inside
        · exact absurd (q.2.1.symm.trans (first ▸ is.2.1)) (by decide)
        · exact same (List.mem_singleton.mp inside)
  have market : ∀ m, MarketOf c pid dex m → (marketAt r.after m).status = (marketAt c m).status ∧
      (∀ side, index (marketAt r.after m) side = index (marketAt c m) side) ∧
      (marketAt r.after m).totalPosPnl = (marketAt c m).totalPosPnl ∧
      (marketAt r.after m).realizedPool = (marketAt c m).realizedPool ∧
      gainKept r.after m p = gainKept c m p ∧
      (marketAt r.after m).windDownSlot = (marketAt c m).windDownSlot := fun m x => by
    have gain := legsNow.2.2 m (dexIs.symm ▸ x)
    by_cases same : m = mkt
    · subst same
      exact ⟨books.2.1, books.2.2.1, books.2.2.2.1, books.2.2.2.2.1, gain, books.2.2.2.2.2⟩
    · have acct : marketAt r.after m = marketAt c m := by
        unfold marketAt
        rw [outside m fun inside => ?_]
        rcases List.mem_cons.mp inside with first | inside
        · exact same first
        · exact absurd (x.2.1.symm.trans (List.mem_singleton.mp inside ▸ h.is.2.1)) (by decide)
      rw [acct]
      exact ⟨rfl, fun _ => rfl, rfl, rfl, gain, rfl⟩
  have old : ∀ x ∈ positions r.after p, x.market ≠ mkt → x ∈ positions c p := legsNow.1
  have flat : ∀ x ∈ positions r.after p, x.market = mkt → x.side = SIDE_FLAT ∧ x.lockedMm = 0 := legsNow.2.1
  refine ⟨r.after, fun m c'' next => Proofs.Exit.of_call Percolator.Core.itself r rfl ok next, holderNow, way,
    fun x member => ?_, books.1, old, fun x member at_ => (flat x member at_).1, fun x member => ?_, market⟩
  · by_cases at_ : x.market = mkt
    · have is_ := flat x member at_
      exact ⟨fun _ => is_.2, fun o => absurd is_.1 o⟩
    · have was := old x member at_
      refine ⟨(legs x was).1, fun o => ?_⟩
      rw [(market x.market (h.leg was).1).2.1]
      exact (legs x was).2 o
  · by_cases at_ : x.market = mkt
    · exact ⟨l, inside, here.trans at_.symm⟩
    · exact ⟨x, old x member at_, rfl⟩

/-- Close what is open, market by market along `todo`. -/
private theorem clear_all {pid dex vault p : Pubkey} {markets : List Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    Proofs.Exit.Holder c pid dex vault p → Proofs.Exit.Legs c p →
    (∀ m ∈ markets, MarketOf c pid dex m ∧
      ((marketAt c m).status = STATUS_WINDDOWN ∨ (marketAt c m).status = STATUS_RESOLVED)) →
    (∀ l ∈ positions c p, l.market ∈ markets) → (∀ l ∈ positions c p, l.side ≠ SIDE_FLAT → l.market ∈ todo) →
    ∃ n c', n ≤ todo.length ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧ Way c c' pid dex [p] ∧
      Proofs.Exit.Legs c' p ∧ (∀ l ∈ positions c' p, l.side = SIDE_FLAT) ∧
      (∀ l ∈ positions c' p, l.market ∈ markets) ∧ Headline.money c' p = Headline.money c p ∧
      ∀ m ∈ markets, (marketAt c' m).status = (marketAt c m).status ∧
        (∀ side, index (marketAt c' m) side = index (marketAt c m) side) ∧
        (marketAt c' m).totalPosPnl = (marketAt c m).totalPosPnl ∧
        (marketAt c' m).realizedPool = (marketAt c m).realizedPool ∧ gainKept c' m p = gainKept c m p ∧
        (marketAt c' m).windDownSlot = (marketAt c m).windDownSlot := by
  intro todo
  induction todo with
  | nil =>
    intro c h legs _ inside open_
    exact ⟨0, c, Nat.le_refl _, .done _, h.ready,
      ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩, legs,
      fun l m => Decidable.byContradiction fun o => List.not_mem_nil (open_ l m o), inside, rfl,
      fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons mkt rest ih =>
    intro c h legs over inside open_
    by_cases still : ∃ l ∈ positions c p, l.market = mkt ∧ l.side ≠ SIDE_FLAT
    · obtain ⟨l, has, here, isOpen⟩ := still
      have listed : mkt ∈ markets := here ▸ inside l has
      have winding : (marketAt c mkt).status = STATUS_WINDDOWN := by
        rcases (over mkt listed).2 with down | resolved
        · exact down
        · exact absurd (here.symm ▸ resolved)
            (((h.ready.sane.2.1 p h.is).2.2.2 l has).2.2.2.2.2.1 isOpen)
      obtain ⟨c1, path, h1, way1, legs1, money1, old1, flat1, from1, market1⟩ :=
        clear_one h (over mkt listed).1 winding legs has here isOpen
      obtain ⟨n, c', few, path', ready', way', legs', sides, inside', money', market'⟩ :=
        ih h1 legs1
          (fun m x => ⟨(way1.markets m).mpr (over m x).1, (market1 m (over m x).1).1.symm ▸ (over m x).2⟩)
          (fun x member => by
            obtain ⟨y, was, same⟩ := from1 x member
            exact same ▸ inside y was)
          (fun x member o => by
            have other : x.market ≠ mkt := fun e => o (flat1 x member e)
            exact (List.mem_cons.mp (open_ x (old1 x member other) o)).resolve_left other)
      refine ⟨n + 1, c', by simp only [List.length_cons]; omega, path n c' path', ready', way1.trans way', legs',
        sides, inside', money'.trans money1, fun m x => ?_⟩
      have one := market1 m (over m x).1
      have more := market' m x
      exact ⟨more.1.trans one.1, fun side => (more.2.1 side).trans (one.2.1 side), more.2.2.1.trans one.2.2.1,
        more.2.2.2.1.trans one.2.2.2.1, more.2.2.2.2.1.trans one.2.2.2.2.1, more.2.2.2.2.2.trans one.2.2.2.2.2⟩
    · obtain ⟨n, c', few, rest'⟩ := ih h legs over inside (fun x member o => by
        refine (List.mem_cons.mp (open_ x member o)).resolve_left fun e => still ⟨x, member, e, o⟩)
      exact ⟨n, c', by simp only [List.length_cons]; omega, rest'⟩

theorem one_holder {c : Chain} {pid dex vault p : Pubkey} {markets : List Pubkey}
    (ready : Proofs.Exit.Ready c pid dex vault) (there : DexOf c pid dex) (is : PortfolioOf c pid dex p)
    (over : ∀ m ∈ markets, MarketOf c pid dex m ∧
      ((marketAt c m).status = STATUS_WINDDOWN ∨ (marketAt c m).status = STATUS_RESOLVED))
    (inside : ∀ l ∈ positions c p, l.market ∈ markets) :
    ∃ n c', n ≤ 9 ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧ Way c c' pid dex [p] ∧
      Flat c' p ∧ (∀ l' ∈ positions c' p, l'.market ∈ markets) ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ∀ m ∈ markets, ((marketAt c m).status ≠ STATUS_ACTIVE → (marketAt c' m).status = (marketAt c m).status ∧
          (marketAt c' m).windDownSlot = (marketAt c m).windDownSlot) ∧
        ((marketAt c' m).status = STATUS_WINDDOWN ∨ (marketAt c' m).status = STATUS_RESOLVED) ∧
        (∀ side, index (marketAt c' m) side = index (marketAt c m) side) ∧
        (marketAt c m).realizedPool.toNat ≤ (marketAt c' m).realizedPool.toNat ∧
        (NoGainCut c m [p] → gainKept c' m p = gainNow c m p ∧
          (marketAt c' m).totalPosPnl.toNat + gainKept c m p =
            (marketAt c m).totalPosPnl.toNat + gainNow c m p) := by
  have h : Proofs.Exit.Holder c pid dex vault p :=
    ⟨ready, is, there, ready.sane.2.2.2 dex (.inl ⟨rfl, there⟩), fun _ x => numbered ready.sane x⟩
  have can : Proofs.Exit.Settles c p := fun l has => by
    rcases (over _ (inside l has)).2 with down | resolved
    · exact .inl down
    · exact .inr (.inl resolved)
  obtain ⟨op, r, which, ok, nobody, atC, atPid, atDex, atP, atKeys, needs⟩ := refresh_call h can
  subst atC atPid atDex atP
  obtain ⟨ready1, move, legs1, money0, paid⟩ :=
    Proofs.Exit.moved Proofs.Exit.keepsCounts h r which ok rfl rfl rfl rfl atKeys needs
  have nothing : Audit.Exit.lockAtRisk r.c r.portfolio.key = 0 := by
    unfold Audit.Exit.lockAtRisk
    split
    · rfl
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro l has on
    simp only [decide_eq_true_eq] at on
    rcases (over _ (inside l has)).2 with down | resolved
    · exact absurd (on.1.symm.trans down) (by decide)
    · exact absurd (on.1.symm.trans resolved) (by decide)
  have money1 : Headline.money r.c r.portfolio.key ≤
      Headline.money r.after r.portfolio.key + lossNow r.c r.portfolio.key := by
    omega
  have kept := Proofs.Exit.moved_kept h r which ok rfl rfl rfl rfl atKeys
  have h1 := h.move ready1 move is
  have inside1 : ∀ l ∈ positions r.after r.portfolio.key, l.market ∈ markets := fun l has => by
    obtain ⟨y, was, same⟩ := kept.legs _ is l has
    exact same ▸ inside y was
  have over1 : ∀ m ∈ markets, MarketOf r.after r.pid r.dex.key m ∧
      ((marketAt r.after m).status = STATUS_WINDDOWN ∨ (marketAt r.after m).status = STATUS_RESOLVED) := by
    intro m x
    refine ⟨(kept.market m).mpr (over m x).1, ?_⟩
    rcases (move.market m (over m x).1).2.2.2.2.2.1 with same | down
    · exact same.symm ▸ (over m x).2
    · exact .inl down
  have few8 : (positions r.after r.portfolio.key).length ≤ 8 := by
    unfold positions
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [List.length_map, List.length_range]
    exact Nat.le_refl _
  obtain ⟨n, c', few, path, ready', way, legs', sides, inside', money', market'⟩ :=
    clear_all ((positions r.after r.portfolio.key).map (·.market)) h1 legs1 over1 inside1
      (fun l has _ => List.mem_map.mpr ⟨l, has, rfl⟩)
  rw [List.length_map] at few
  have first : Way r.c r.after r.pid r.dex.key [r.portfolio.key] :=
    ⟨kept.slot, kept.market, kept.portfolio, kept.others,
      fun k q no => move.others k (fun e => no (List.mem_singleton.mpr e)) q, kept.owner⟩
  refine ⟨n + 1, c', by omega, Proofs.Exit.of_call Percolator.Core.itself r nobody ok path, ready', first.trans way,
    fun l has => ⟨sides l has, (legs' l has).1 (sides l has)⟩, inside', money'.symm ▸ money1, fun m x => ?_⟩
  have calm := (move.market m (over m x).1).2
  have later := market' m x
  have booked : gainKept r.after m r.portfolio.key = gainNow r.c m r.portfolio.key ∧
      (marketAt r.after m).totalPosPnl.toNat + gainKept r.c m r.portfolio.key =
        (marketAt r.c m).totalPosPnl.toNat + gainKept r.after m r.portfolio.key ∧
      (marketAt r.c m).realizedPool.toNat ≤ (marketAt r.after m).realizedPool.toNat := by
    rcases (over m x).2 with down | resolved
    · have is_ := paid m (over m x).1 down
      exact ⟨is_.gain, is_.owed, is_.pool⟩
    · exact resolved_paid r which ok h atKeys (over m x).1 resolved
  refine ⟨fun over_ => ?_, ?_, fun side => (later.2.1 side).trans (calm.2.2.2.2.2 side), ?_, fun _ => ?_⟩
  · have kept_ := move.settled m (over m x).1 over_
    exact ⟨later.1.trans kept_.1, later.2.2.2.2.2.trans kept_.2⟩
  · rw [later.1]
    exact (over1 m x).2
  · rw [later.2.2.2.1]
    exact booked.2.2
  · rw [later.2.2.2.2.1, later.2.2.1, ← booked.1]
    exact ⟨rfl, booked.2.1⟩

/-! ### Then all holders, one after the other -/

theorem positions_same {a b : Chain} {p : Pubkey} (same : b.acctOrEmpty p = a.acctOrEmpty p) :
    positions b p = positions a p := by
  unfold positions
  rw [same]

theorem money_same {a b : Chain} {p : Pubkey} (same : b.acctOrEmpty p = a.acctOrEmpty p) :
    Headline.money b p = Headline.money a p := by
  unfold Headline.money portfolioAt
  rw [same]

theorem kept_same {a b : Chain} {m p : Pubkey} (same : b.acctOrEmpty p = a.acctOrEmpty p) :
    gainKept b m p = gainKept a m p := by
  unfold gainKept
  rw [positions_same same]

/-- The cut of a gain does not touch a loss. -/
private theorem loss_uncut (m : Rec.Market) (owed : Nat) (l : Rec.Leg) :
    (-((l.posPnl.toNat : Int) + PortfolioText.resultOf m owed l)).toNat =
      (-((l.posPnl.toNat : Int) + max (-(most : Int)) (rawResult m l))).toNat := by
  unfold PortfolioText.resultOf rawResult
  have most : (most : Int) = 18446744073709551615 := by decide
  have fit : l.posPnl.toNat < 2 ^ 64 := l.posPnl.toNat_lt
  split
  · omega
  · dsimp only
    generalize (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
      (POS_SCALE.toNat * K_SCALE.toNat) = x
    by_cases neg : x < 0
    · rw [Int.min_eq_left (by omega)]
    · rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonpos (by omega)]

private theorem rawResult_index {m m' : Rec.Market} (same : ∀ side, index m' side = index m side) (l : Rec.Leg) :
    rawResult m' l = rawResult m l := by
  unfold rawResult
  rw [same]

/-- What the gains of `q` in `m` can add at most. -/
private def rise (c : Chain) (m q : Pubkey) : Nat :=
  (((positions c q).filter (·.market = m)).map fun l => (rawResult (marketAt c m) l).toNat).sum

private theorem booked_uncut (market : Rec.Market) (owed : Nat) (l : Rec.Leg) (kept : l.posPnl.toNat ≤ owed)
    (room : owed + (rawResult market l).toNat ≤ most) :
    ((l.posPnl.toNat : Int) + PortfolioText.resultOf market owed l).toNat =
      ((l.posPnl.toNat : Int) + max (-(most : Int)) (rawResult market l)).toNat := by
  unfold PortfolioText.resultOf
  unfold rawResult at room ⊢
  have same : (most : Int) = 18446744073709551615 := by decide
  have is : most = 18446744073709551615 := by decide
  split
  · omega
  · rename_i open_
    rw [ite_eq_right open_] at room
    dsimp only
    omega

private theorem booked_le (market : Rec.Market) (owed : Nat) (l : Rec.Leg) :
    ((l.posPnl.toNat : Int) + PortfolioText.resultOf market owed l).toNat ≤
      l.posPnl.toNat + (rawResult market l).toNat := by
  unfold PortfolioText.resultOf rawResult
  have same : (most : Int) = 18446744073709551615 := by decide
  split
  · omega
  · dsimp only
    omega

private theorem sum_map_add_le {α : Type} (f g h : α → Nat) (l : List α) (each : ∀ x ∈ l, f x ≤ g x + h x) :
    (l.map f).sum ≤ (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have first := each a List.mem_cons_self
    have rest := ih fun x m => each x (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem le_sum_of_mem {α : Type} (f : α → Nat) {x : α} {l : List α} (member : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => exact absurd member List.not_mem_nil
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | member
    · omega
    · have := ih member
      omega

private theorem gainNow_le (c : Chain) (m q : Pubkey) : gainNow c m q ≤ gainKept c m q + rise c m q := by
  unfold gainNow gainKept rise
  refine sum_map_add_le _ _ _ _ fun l member => ?_
  have market : l.market = m := of_decide_eq_true (List.mem_filter.mp member).2
  unfold Headline.booked Headline.result
  rw [market]
  exact booked_le _ _ _

/-- A gain is not larger than what the market owes (`Sane`). -/
private theorem kept_le {c : Chain} {pid dex m q : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex q)
    (market : MarketOf c pid dex m) {l : Rec.Leg} (held : l ∈ (positions c q).filter (·.market = m)) :
    l.posPnl.toNat ≤ (marketAt c m).totalPosPnl.toNat := by
  have all := (sane.1 [q] (by simp) (fun p member => (List.mem_singleton.mp member) ▸ is) m market).2.2.1
  unfold heldIn at all
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at all
  exact Nat.le_trans (le_sum_of_mem (·.posPnl.toNat) held) all

/-- While no gain is cut, what `q` gains does not depend on what the market owes. -/
private theorem gainNow_uncut {c : Chain} {pid dex m q : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex q)
    (market : MarketOf c pid dex m) (room : (marketAt c m).totalPosPnl.toNat + rise c m q ≤ most) :
    gainNow c m q = (((positions c q).filter (·.market = m)).map fun l =>
      ((l.posPnl.toNat : Int) + max (-(most : Int)) (rawResult (marketAt c m) l)).toNat).sum := by
  unfold gainNow
  refine congrArg List.sum (List.map_congr_left fun l member => ?_)
  have here : l.market = m := of_decide_eq_true (List.mem_filter.mp member).2
  unfold Headline.booked Headline.result
  rw [here]
  refine booked_uncut _ _ _ (kept_le sane is market member) (Nat.le_trans (Nat.add_le_add_left ?_ _) room)
  exact le_sum_of_mem (fun l => (rawResult (marketAt c m) l).toNat) member

theorem settle_all {pid dex vault : Pubkey} {markets : List Pubkey} : ∀ (holders : List Pubkey) {c : Chain},
    Proofs.Exit.Ready c pid dex vault → DexOf c pid dex → holders.Nodup → (∀ p ∈ holders, PortfolioOf c pid dex p) →
    (∀ m ∈ markets, MarketOf c pid dex m ∧
      ((marketAt c m).status = STATUS_WINDDOWN ∨ (marketAt c m).status = STATUS_RESOLVED)) →
    (∀ p ∈ holders, ∀ l ∈ positions c p, l.market ∈ markets) →
    ∃ n c', n ≤ 9 * holders.length ∧ Unsigned pid c n c' ∧ Proofs.Exit.Ready c' pid dex vault ∧
      Way c c' pid dex holders ∧
      (∀ p ∈ holders, Flat c' p ∧ (∀ l' ∈ positions c' p, l'.market ∈ markets) ∧
        Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
      ∀ m ∈ markets, ((marketAt c m).status ≠ STATUS_ACTIVE → (marketAt c' m).status = (marketAt c m).status ∧
          (marketAt c' m).windDownSlot = (marketAt c m).windDownSlot) ∧
        ((marketAt c' m).status = STATUS_WINDDOWN ∨ (marketAt c' m).status = STATUS_RESOLVED) ∧
        (∀ side, index (marketAt c' m) side = index (marketAt c m) side) ∧
        (marketAt c m).realizedPool.toNat ≤ (marketAt c' m).realizedPool.toNat ∧
        (NoGainCut c m holders → (∀ p ∈ holders, gainKept c' m p = gainNow c m p) ∧
          (marketAt c' m).totalPosPnl.toNat + (holders.map (gainKept c m)).sum =
            (marketAt c m).totalPosPnl.toNat + (holders.map (gainNow c m)).sum) := by
  intro holders
  induction holders with
  | nil =>
    intro c ready _ _ _ over _
    refine ⟨0, c, Nat.le_refl _, .done _, ready, ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ => rfl⟩, fun _ x => absurd x List.not_mem_nil, fun m x =>
      ⟨fun _ => ⟨rfl, rfl⟩, (over m x).2,
      fun _ => rfl, Nat.le_refl _, fun _ => ⟨fun _ y => absurd y List.not_mem_nil, by simp only [List.map_nil]⟩⟩⟩
  | cons p rest ih =>
    intro c ready there once are over inside
    have out : p ∉ rest := (List.nodup_cons.mp once).1
    obtain ⟨n₁, c₁, few₁, path₁, ready₁, way₁, flat₁, inside₁, money₁, market₁⟩ :=
      one_holder ready there (are p List.mem_cons_self) over (inside p List.mem_cons_self)
    have dexSame : c₁.acctOrEmpty dex = c.acctOrEmpty dex := by
      refine way₁.apart dex (fun m => ?_) (fun q => ?_)
      · have := there.2.2.symm.trans m.2.2.1
        revert this
        decide
      · have := there.2.2.symm.trans q.2.2.1
        revert this
        decide
    have other : ∀ q ∈ rest, c₁.acctOrEmpty q = c.acctOrEmpty q := fun q member =>
      way₁.bystanders q (are q (List.mem_cons_of_mem _ member))
        (fun x => out ((List.mem_singleton.mp x) ▸ member))
    obtain ⟨n₂, c₂, few₂, path₂, ready₂, way₂, holder₂, market₂⟩ :=
      ih ready₁ (by unfold DexOf at there ⊢; rw [dexSame]; exact there) (List.nodup_cons.mp once).2
        (fun q member => (way₁.portfolios q).mpr (are q (List.mem_cons_of_mem _ member)))
        (fun m member => ⟨(way₁.markets m).mpr (over m member).1, (market₁ m member).2.1⟩)
        (fun q member l legs => inside q (List.mem_cons_of_mem _ member) l (positions_same (other q member) ▸ legs))
    have wide : Way c c₁ pid dex (p :: rest) :=
      ⟨way₁.slot, way₁.markets, way₁.portfolios, way₁.apart,
        fun k is no => way₁.bystanders k is (fun x => no ((List.mem_singleton.mp x) ▸ List.mem_cons_self)),
        way₁.owners⟩
    have wide₂ : Way c₁ c₂ pid dex (p :: rest) :=
      ⟨way₂.slot, way₂.markets, way₂.portfolios, way₂.apart,
        fun k is no => way₂.bystanders k is (fun x => no (List.mem_cons_of_mem _ x)), way₂.owners⟩
    have stays : c₂.acctOrEmpty p = c₁.acctOrEmpty p :=
      way₂.bystanders p ((way₁.portfolios p).mpr (are p List.mem_cons_self)) out
    refine ⟨n₁ + n₂, c₂, by simp only [List.length_cons]; omega, unsigned_trans path₁ path₂, ready₂,
      wide.trans wide₂, fun q member => ?_, fun m member => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · refine ⟨?_, fun l legs => inside₁ l (positions_same stays ▸ legs), money_same stays ▸ money₁⟩
        unfold Flat
        rw [positions_same stays]
        exact flat₁
      · obtain ⟨flat, legs, money⟩ := holder₂ q member
        refine ⟨flat, legs, ?_⟩
        have loss : lossNow c₁ q = lossNow c q := by
          unfold lossNow
          rw [positions_same (other q member)]
          refine congrArg List.sum (List.map_congr_left fun l held => ?_)
          unfold Headline.booked Headline.result
          rw [loss_uncut, loss_uncut,
            rawResult_index (market₁ _ (inside q (List.mem_cons_of_mem _ member) l held)).2.2.1]
        rw [money_same (other q member), loss] at money
        exact money
    · obtain ⟨down₁, -, index₁, pool₁, cut₁⟩ := market₁ m member
      obtain ⟨down₂, either₂, index₂, pool₂, cut₂⟩ := market₂ m member
      refine ⟨fun x => have a := down₁ x
        have b := down₂ (a.1.symm ▸ x)
        ⟨b.1.trans a.1, b.2.trans a.2⟩, either₂, fun side => (index₂ side).trans (index₁ side),
        Nat.le_trans pool₁ pool₂, fun uncut => ?_⟩
      have all : (marketAt c m).totalPosPnl.toNat + (rise c m p + (rest.map (rise c m)).sum) ≤ most := uncut
      obtain ⟨keptP, sum₁⟩ := cut₁ (show (marketAt c m).totalPosPnl.toNat + (rise c m p + 0) ≤ most by omega)
      have riseSame : ∀ q ∈ rest, rise c₁ m q = rise c m q := fun q held => by
        unfold rise
        rw [positions_same (other q held)]
        exact congrArg List.sum (List.map_congr_left fun l _ => by rw [rawResult_index index₁])
      have upper : (marketAt c₁ m).totalPosPnl.toNat ≤ (marketAt c m).totalPosPnl.toNat + rise c m p := by
        have := gainNow_le c m p
        omega
      have uncut₁ : NoGainCut c₁ m rest := by
        change (marketAt c₁ m).totalPosPnl.toNat + (rest.map (rise c₁ m)).sum ≤ most
        rw [show rest.map (rise c₁ m) = rest.map (rise c m) from List.map_congr_left riseSame]
        omega
      obtain ⟨keptRest, sum₂⟩ := cut₂ uncut₁
      have nowSame : ∀ q ∈ rest, gainNow c₁ m q = gainNow c m q := fun q held => by
        have isC := are q (List.mem_cons_of_mem _ held)
        have each := le_sum_of_mem (rise c m) held
        rw [gainNow_uncut ready₁.sane ((way₁.portfolios q).mpr isC) ((way₁.markets m).mpr (over m member).1)
            (by rw [riseSame q held]; omega),
          gainNow_uncut ready.sane isC (over m member).1 (by omega), positions_same (other q held)]
        exact congrArg List.sum (List.map_congr_left fun l _ => by rw [rawResult_index index₁])
      refine ⟨fun q held => ?_, ?_⟩
      · rcases List.mem_cons.mp held with rfl | held
        · exact (kept_same stays).trans keptP
        · exact (keptRest q held).trans (nowSame q held)
      · rw [show rest.map (gainNow c₁ m) = rest.map (gainNow c m) from List.map_congr_left nowSame,
          show rest.map (gainKept c₁ m) = rest.map (gainKept c m) from
            List.map_congr_left fun q held => kept_same (other q held)] at sum₂
        simp only [List.map_cons, List.sum_cons]
        omega

theorem attempt_zero {op : UInt8} (d : Attempt program op 1) : ∃ d' : Attempt program op 0, d'.c = d.c ∧ d'.pid = d.pid ∧ d'.sg = d.sg ∧ d'.after = d.after ∧ (d.ok → d'.ok) := by
  (refine
      ⟨Attempt.mk d.c d.pid d.sg d.ix d.metas d.cpi d.linked d.returns (Nat.zero_le _) d.fits
          d.opcode d.policy d.unlinked,
        ?_⟩)
  simp_all only [true_and]
  apply And.intro
  · rfl
  · intro a
    exact a

theorem unsigned_step_zero {pid : Pubkey} {op : UInt8} (d : Attempt program op 0) (hp : d.pid = pid) (hs : d.sg = []) (ok : d.ok) : Unsigned pid d.c 1 d.after := by
  have h_use := Unsigned.step d hp hs ok (Unsigned.done _)
  simp_all only [Nat.zero_add]

theorem unsigned_one_attempt {pid : Pubkey} (d : Attempt program IxOp.resolveMarket 1) (hp : d.pid = pid) (hs : d.sg = []) (ok : d.ok) : Unsigned pid d.c 1 d.after := by
  set_option tactic.hygienic false in cases attempt_zero d
  simp_all only [forall_const]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  have fwd := unsigned_step_zero w left_1 left_2 right
  simp_all only

theorem unsigned_one_resolve {pid : Pubkey} {c : Chain} (d : Resolve.ResolveCall) (hc : d.c = c) (hp : d.pid = pid) (hs : d.sg = []) (ok : Attempt.ok d) : Unsigned pid c 1 (Attempt.after d) := by
  have h_lem := @unsigned_one_attempt
  subst hc hp
  simp_all only

end Percolator.Core.Proofs.EverybodyOutDex

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOutDex."
