import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.HistoryMoneyAll
import Percolator.Core.Proofs.PaysStep

/-!
# One step changes the records of one DEX only

`RowStep` is what one call shows: the records that change, a record that the call makes included, all belong to one DEX,
and if the vault of that DEX falls, one account of the call paid it, as its signer allowed. Two sentences of the never
page follow: `DexesAreApart` and `VaultFallsOnlyForSigners`. The vault of another DEX does not fall, by the books
(`MoneyStep.books`), because none of its records changed.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Apart

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Booked

/-- `k` is a record of the DEX `x`, before or after, and its data or its owner changed. -/
def Moves (pid x : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  (OfDex c pid x k ∨ OfDex c' pid x k) ∧
  ¬ ((c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)

/-- If account `k` changes, it is a record of no DEX but `x`. -/
def Only (pid x : Pubkey) (c c' : Chain) (k : Pubkey) : Prop := ∀ y, Moves pid y c c' k → y = x

def OneDex (pid : Pubkey) (c c' : Chain) : Prop :=
  ∀ x y j k, Moves pid x c c' j → Moves pid y c c' k → x = y

/-- If the vault of `x` falls, one account of the call covers it with what its signer took out. -/
def Falls (dep : Deployment) (metas : List TxAccMeta) (sg : List Pubkey) (x : Pubkey) (c c' : Chain) : Prop :=
  DexOf c dep.progId x → OnlyItSigns dep (vaultOf c x) → tokens c' (vaultOf c x) < tokens c (vaultOf c x) →
    ∃ k ∈ metas.map (·.key),
      tokens c (vaultOf c x) - tokens c' (vaultOf c x) ≤ signedAway c c' dep.progId x sg k

def RowStep (dep : Deployment) (metas : List TxAccMeta) (sg : List Pubkey) (c c' : Chain) : Prop :=
  OneDex dep.progId c c' ∧ ∀ x k, Moves dep.progId x c c' k → Falls dep metas sg x c c'

/-- One for each `IxOp`. -/
def ApartOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  RowStep dep metas sg c c'

/-! ### The kinds of account -/

theorem ofDex_same {pid y k : Pubkey} {c c' : Chain} (same : c'.acctOrEmpty k = c.acctOrEmpty k)
    (is : OfDex c' pid y k) : OfDex c pid y k := by
  rcases is with ⟨rfl, is⟩ | is | is
  · refine .inl ⟨rfl, ?_⟩
    unfold DexOf at is ⊢
    rwa [same] at is
  · refine .inr (.inl ?_)
    unfold MarketOf marketAt at is ⊢
    rwa [same] at is
  · refine .inr (.inr ?_)
    unfold PortfolioOf portfolioAt at is ⊢
    rwa [same] at is

theorem Only.same {pid x k : Pubkey} {c c' : Chain} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) : Only pid x c c' k :=
  fun _ moves => absurd ⟨data, owner⟩ moves.2

/-- If `k` is a record in `c`, it is one of `x`. -/
def Home (x : Pubkey) (c : Chain) (k : Pubkey) : Prop := ∀ pid y, OfDex c pid y k → y = x

theorem Only.home {pid x k : Pubkey} {c c' : Chain} (before : Home x c k) (after : Home x c' k) : Only pid x c c' k :=
  fun y moves => moves.1.elim (before pid y) (after pid y)

theorem Only.one {pid x : Pubkey} {c c' : Chain} (only : ∀ k, Only pid x c c' k) : OneDex pid c c' :=
  fun y z j k first second => (only j y first).trans (only k z second).symm

private theorem sizes : Rec.Market.size.toNat ≠ Rec.Dex.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide

theorem Home.market {x k : Pubkey} {c : Chain} (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (dex : (marketAt c k).dex = x) : Home x c k := by
  rintro pid y (⟨rfl, is⟩ | is | is)
  · exact absurd (size.symm.trans is.2.1) sizes.1
  · exact is.2.2.2.symm.trans dex
  · exact absurd (is.2.1.symm.trans size) sizes.2.2

theorem Home.portfolio {x k : Pubkey} {c : Chain}
    (size : (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat) (dex : (portfolioAt c k).dex = x) :
    Home x c k := by
  rintro pid y (⟨rfl, is⟩ | is | is)
  · exact absurd (size.symm.trans is.2.1) sizes.2.1
  · exact absurd (size.symm.trans is.2.1) sizes.2.2
  · exact is.2.2.2.symm.trans dex

theorem Home.dex {x : Pubkey} {c : Chain} (size : (c.acctOrEmpty x).data.size = Rec.Dex.size.toNat) : Home x c x := by
  rintro pid y (⟨same, -⟩ | is | is)
  · exact same.symm
  · exact absurd (is.2.1.symm.trans size) sizes.1
  · exact absurd (is.2.1.symm.trans size) sizes.2.1

/-- An account of no record's length. -/
theorem Home.none {x k : Pubkey} {c : Chain}
    (size : (c.acctOrEmpty k).data.size = 165 ∨ (c.acctOrEmpty k).data.size = 0) : Home x c k := by
  have no : ∀ n : Nat, n = 165 ∨ n = 0 → n ≠ Rec.Dex.size.toNat ∧ n ≠ Rec.Market.size.toNat ∧
      n ≠ Rec.Portfolio.accountSize.toNat := by
    rintro n (rfl | rfl)
    all_goals decide
  obtain ⟨d, m, p⟩ := no _ size
  rintro pid y (⟨rfl, is⟩ | is | is)
  · exact absurd is.2.1 d
  · exact absurd is.2.1 m
  · exact absurd is.2.1 p

/-- An account that was never used is no record: its first four bytes are 0. -/
theorem Home.blank {x k : Pubkey} {c : Chain} (zero : byteArrayReadU32 (c.acctOrEmpty k).data 0 = 0) : Home x c k := by
  have no : (0 : UInt32) ≠ Rec.Dex.marker ∧ (0 : UInt32) ≠ Rec.Market.marker ∧
      (0 : UInt32) ≠ Rec.Portfolio.marker := by decide
  rintro pid y (⟨rfl, is⟩ | is | is)
  · exact absurd (zero.symm.trans is.2.2) no.1
  · exact absurd (zero.symm.trans is.2.2.1) no.2.1
  · exact absurd (zero.symm.trans is.2.2.1) no.2.2

theorem Home.of_eq {x k : Pubkey} {c c' : Chain} (home : Home x c k)
    (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Home x c' k :=
  fun pid y is => home pid y (ofDex_same same is)

/-- What a call that moves no tokens does with account `k`: nothing but its SOL, or it is no token account, and a record
    of `x` at most. -/
def Kind (x : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  ((c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) ∨
  ((c.acctOrEmpty k).data.size ≠ 165 ∧ Home x c k ∧ Home x c' k)

theorem Kind.only {pid x k : Pubkey} {c c' : Chain} (kind : Kind x c c' k) : Only pid x c c' k :=
  kind.elim (fun same => .same same.1 same.2) fun ⟨_, before, after⟩ => .home before after

/-- Only the accounts in `keys` change. -/
theorem kinds {x : Pubkey} {c c' : Chain} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : ∀ k ∈ keys, Kind x c c' k) :
    ∀ k, Kind x c c' k := fun k => by
  by_cases mine : k ∈ keys
  · exact each k mine
  · exact .inl ⟨by rw [rest k mine], by rw [rest k mine]⟩

/-! ### From the instruction to the end of the transaction -/

private theorem ofDex_size {c : Chain} {pid y k : Pubkey} (is : OfDex c pid y k) :
    (c.acctOrEmpty k).data.size ≠ 0 := by
  have no : Rec.Dex.size.toNat ≠ 0 ∧ Rec.Market.size.toNat ≠ 0 ∧ Rec.Portfolio.accountSize.toNat ≠ 0 := by decide
  rcases is with ⟨rfl, is⟩ | is | is
  · exact is.2.1 ▸ no.1
  · exact is.2.1 ▸ no.2.1
  · exact is.2.1 ▸ no.2.2

/-- What changed at the end of the instruction still shows when the transaction has removed the empty accounts. -/
theorem moves_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (step : Step d.pid d.c d.committed) (numbered : Numbered d.c d.pid) (sane : ∀ dex, Sane d.committed d.pid dex)
    {y k : Pubkey} (moves : Moves d.pid y d.c d.committed k) : Moves d.pid y d.c d.after k := by
  have either := removed d.c d.committed k
  rw [← d.after_eq ok] at either
  rcases either with eq | ⟨-, empty, zero, -⟩
  · refine ⟨moves.1.imp id (ofDex_same eq.symm), ?_⟩
    rw [eq]
    exact moves.2
  · rcases moves.1 with was | now
    · refine ⟨.inl was, fun same => ?_⟩
      rw [same.1] at empty
      exact ofDex_size was empty
    · refine absurd zero ?_
      rcases now with ⟨rfl, now⟩ | now | now
      · rcases step.fresh _ now with old | new
        · exact (step.dexes _ ⟨old, (numbered.dexes _ old).1⟩).1.2
        · exact new.1
      · exact (sane y).2.2.2 k (.inr (.inl now))
      · exact (sane y).2.2.2 k (.inr (.inr now))

/-- No token account changes, except for its SOL. -/
def TokensStay (c c' : Chain) : Prop := ∀ k, (c.acctOrEmpty k).owner = splTokenProgId →
  (c.acctOrEmpty k).data.size = 165 →
  (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner

/-- A call that moves no tokens. -/
theorem row_of_kinds {dep : Deployment} {metas : List TxAccMeta} {sg : List Pubkey} {c c' : Chain} (money : Money dep c)
    (one : OneDex dep.progId c c') (token : TokensStay c c') : RowStep dep metas sg c c' := by
  refine ⟨one, fun x _ _ is onlyIt falls => ?_⟩
  obtain ⟨data, owner⟩ := token (vaultOf c x) (money.safe x is onlyIt).1.1.1 (money.safe x is onlyIt).1.1.2.1
  refine absurd falls (Nat.not_lt.mpr (Nat.le_of_eq ?_))
  unfold tokens ChainAcct.splAmount
  simp only [data, owner]

/-- A call that moves tokens from `src` to `dst`, and changes one record. -/
theorem row_of_payment {dep : Deployment} {metas : List TxAccMeta} {sg : List Pubkey} {c c' : Chain}
    {x record src dst mint auth : Pubkey} {amount : UInt64} (moved : Transferred c c' mint src dst auth amount)
    (rest : ∀ k ∉ [record, src, dst], c'.acctOrEmpty k = c.acctOrEmpty k) (before : Home x c record)
    (after : Home x c' record) (falls : Falls dep metas sg x c c') : RowStep dep metas sg c c' := by
  suffices only : ∀ k, Only dep.progId x c c' k from
    ⟨Only.one only, fun y k moves => only k y moves ▸ falls⟩
  intro k
  by_cases mine : k ∈ [record, src, dst]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · exact .home before after
    · exact .home (.none (.inl moved.source.2.1)) (.none (.inl (moved.sourceBytes.2.1.trans moved.source.2.1)))
    · exact .home (.none (.inl moved.destination.2.1))
        (.none (.inl (moved.destinationBytes.2.1.trans moved.destination.2.1)))
  · exact .same (by rw [rest k mine]) (by rw [rest k mine])

/-- Tokens that arrive in the vault. -/
theorem falls_never {dep : Deployment} {metas : List TxAccMeta} {sg : List Pubkey} {c c' : Chain}
    {x src dst mint auth : Pubkey} {amount : UInt64} (moved : Transferred c c' mint src dst auth amount)
    (isVault : dst = vaultOf c x) : Falls dep metas sg x c c' := by
  intro _ _ less
  rw [← isVault, tokens_eq (.inl moved.destination.1),
    tokens_eq (.inl (moved.destinationBytes.1.trans moved.destination.1)), moved.arrived] at less
  exact absurd less (Nat.not_lt.mpr (Nat.le_add_right _ _))

/-- Tokens that leave the vault, and what the signer took out of `record`. -/
theorem falls_by {dep : Deployment} {metas : List TxAccMeta} {sg : List Pubkey} {c c' : Chain}
    {x record src dst mint auth : Pubkey} {amount : UInt64} (moved : Transferred c c' mint src dst auth amount)
    (isVault : src = vaultOf c x) (listed : record ∈ metas.map (·.key))
    (paid : amount.toNat ≤ signedAway c c' dep.progId x sg record) : Falls dep metas sg x c c' := by
  intro _ _ _
  refine ⟨record, listed, Nat.le_trans ?_ paid⟩
  rw [← isVault, tokens_eq (.inl moved.source.1), tokens_eq (.inl (moved.sourceBytes.1.trans moved.source.1)),
    ← moved.left]
  omega

/-- What the proof of a row may use of its attempt `d`. -/
structure Given {run : Ptr → SolanaM Unit} {op : UInt8} (dep : Deployment) (d : Attempt run op 0) : Prop where
  ok : d.ok
  pid : d.pid = dep.progId
  money : Money dep d.c
  numbered : Numbered d.c d.pid
  sane : ∀ dex, Sane d.c d.pid dex
  step : Step d.pid d.c d.committed
  saneAfter : ∀ dex, Sane d.committed d.pid dex

theorem of_attempts {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ dep (d : Attempt run op 0), Given dep d → RowStep dep d.metas d.sg d.c d.committed) : ApartOpStep op :=
  fun dep c c' metas sg data calls reached byte one => by
    obtain ⟨numbered, sane⟩ := reached_sane opsStep reached
    have money := HistoryMoneyAll.vaults_cover opsStep reached
    have after := saneOpStep_all op dep c c' metas sg data calls reached numbered sane byte one
    refine Pays.of_call routed (Q := fun b => Step dep.progId c b ∧ (∀ dex, Sane b dep.progId dex) →
      RowStep dep metas sg c b) reached.1 byte one (fun d ok pid isC isMetas isSg after => ?_) after
    subst isC isMetas isSg
    rw [← pid] at numbered sane after
    exact each dep d ⟨ok, pid, money, numbered, sane, after.1, after.2⟩

theorem of_kinds {pid x : Pubkey} {c c' : Chain} (each : ∀ k, Kind x c c' k) : OneDex pid c c' ∧ TokensStay c c' :=
  ⟨Only.one fun k => (each k).only, fun k _ long => (each k).resolve_right fun other => other.1 long⟩

/-- A row that moves no tokens, about the chain right after the instruction. -/
theorem of_each {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) →
      OneDex d.pid d.c d.after ∧ TokensStay d.c d.after) : ApartOpStep op :=
  of_attempts routed fun dep d g => by
    obtain ⟨one, stay⟩ := each d g.ok g.sane
    have after {y k : Pubkey} := moves_after (y := y) (k := k) d g.ok g.step g.numbered g.saneAfter
    refine row_of_kinds g.money (g.pid ▸ fun x y j k first second => one x y j k (after first) (after second))
      fun k owner long => ?_
    have same := stay k owner long
    have either := removed d.c d.committed k
    rw [← d.after_eq g.ok] at either
    rcases either with eq | ⟨-, empty, -⟩
    · rwa [eq] at same
    · rw [same.1, long] at empty
      exact absurd empty (by decide)

/-! ### The sentences -/

/-- The records of `b` did not move, so the books say that its vault did not fall. -/
theorem vault_stays {dep : Deployment} {b : Pubkey} {c c' : Chain} {e : TxEntry}
    (reached : Reached Percolator.Core.program dep c) (one : EntryStep dep c e c') (is : DexOf c dep.progId b)
    (onlyIt : OnlyItSigns dep (vaultOf c b))
    (still : ∀ k, OfDex c dep.progId b k ∨ OfDex c' dep.progId b k →
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) :
    tokens c (vaultOf c b) ≤ tokens c' (vaultOf c b) := by
  have money := HistoryMoneyAll.vaults_cover opsStep reached
  have does := (money_entry opsStep HistoryMoneyAll.opMoney_all reached money one).2
  obtain ⟨-, ⟨mine, -, gained, -⟩ | ⟨-, more⟩⟩ := does.books b is onlyIt (money.safe b is onlyIt)
  rotate_left
  · exact more
  have owed : ∀ r, owedBy c' dep.progId b r = owedBy c dep.progId b r := by
    intro r
    by_cases record : OfDex c dep.progId b r ∨ OfDex c' dep.progId b r
    · obtain ⟨data, owner⟩ := still r record
      unfold owedBy MarketOf PortfolioOf marketAt portfolioAt
      simp only [data, owner]
      congr
    · have none_ : ∀ s : Chain, ¬ OfDex s dep.progId b r → owedBy s dep.progId b r = 0 := fun s no =>
        (ite_eq_right fun m => no (.inr (.inl m))).trans (ite_eq_right fun p => no (.inr (.inr p)))
      rw [none_ c fun is => record (.inl is), none_ c' fun is => record (.inr is)]
  have sum : owedByAll c' dep.progId b mine = owedByAll c dep.progId b mine := by
    unfold owedByAll
    rw [List.map_congr_left fun r _ => owed r]
  omega

/-- A step without a call of this program leaves every record alone. -/
theorem other_still {dep : Deployment} {c c' : Chain} {p : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (one : EntryStep dep c (.other p) c') (a k : Pubkey)
    (is : OfDex c dep.progId a k ∨ OfDex c' dep.progId a k) :
    (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by
  rcases is with was | now
  · have owner : (c.acctOrEmpty k).owner = dep.progId := by
      rcases was with ⟨rfl, is⟩ | is | is
      all_goals exact is.1
    have same := other_data reached.2.1 one k owner
    exact ⟨same.2.1, same.1⟩
  · have same := other_records reached.2.1 one a k (by
      rcases now with ⟨rfl, is⟩ | is | is
      · exact .inr (.inr is)
      · exact .inl is
      · exact .inr (.inl is))
    exact ⟨same.2, same.1⟩

theorem row_of_listed (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, ApartOpStep op) {dep : Deployment}
    {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (reached : Reached Percolator.Core.program dep c) (one : EntryStep dep c (.ours metas sg data calls) c') :
    RowStep dep metas sg c c' := by
  have entry : dep.entrypoint = Percolator.Core.program := reached.1
  obtain ⟨bounds, ran⟩ := one.ran
  rw [entry] at ran
  exact each _ (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2 dep c c' metas sg data calls reached rfl one

/-- **Two DEXes have nothing to do with each other**, from the list of operations. -/
theorem dexesAreApart (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, ApartOpStep op) :
    Audit.Never.DexesAreApart := by
  intro dep a b k j c c' e ⟨reached, isA, one⟩ isB ne onlyIt isK changed isJ
  suffices still : ∀ r, OfDex c dep.progId b r ∨ OfDex c' dep.progId b r →
      (c'.acctOrEmpty r).data = (c.acctOrEmpty r).data ∧ (c'.acctOrEmpty r).owner = (c.acctOrEmpty r).owner from
    ⟨(still j (.inl isJ)).1, vault_stays reached one isB onlyIt still⟩
  cases e with
  | ours metas sg data calls =>
    have one := (row_of_listed each reached one).1
    have moves : Moves dep.progId a c c' k := ⟨isK, fun same => changed same.1⟩
    exact fun r is => Decidable.byContradiction fun other => ne (one a b k r moves ⟨is, other⟩)
  | other p => exact absurd (other_still reached one a k isK).1 changed

private theorem le_sum {f : Pubkey → Nat} {k : Pubkey} : ∀ {ks : List Pubkey}, k ∈ ks → f k ≤ (ks.map f).sum
  | [], inside => absurd inside List.not_mem_nil
  | j :: rest, inside => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp inside with rfl | later
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum later) (Nat.le_add_left _ _)

/-- **A vault falls only by what signers took out**, from the list of operations. -/
theorem vaultFallsOnlyForSigners (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, ApartOpStep op) :
    Audit.Never.VaultFallsOnlyForSigners := by
  intro dep dex c c' e ⟨reached, is, one⟩ onlyIt falls
  cases e with
  | ours metas sg data calls =>
    suffices paid : ∃ k ∈ metas.map (·.key), tokens c (vaultOf c dex) - tokens c' (vaultOf c dex) ≤
        signedAway c c' dep.progId dex sg k by
      obtain ⟨k, listed, covers⟩ := paid
      exact ⟨metas, sg, data, calls, rfl, Nat.le_trans covers (le_sum (List.mem_eraseDups.mpr listed))⟩
    refine Decidable.byContradiction fun unpaid => ?_
    refine absurd falls (Nat.not_lt.mpr (vault_stays reached one is onlyIt fun k record => ?_))
    exact Decidable.byContradiction fun other =>
      unpaid ((row_of_listed each reached one).2 dex k ⟨record, other⟩ is onlyIt falls)
  | other p => exact absurd falls (Nat.not_lt.mpr (vault_stays reached one is onlyIt (other_still reached one dex)))

end Percolator.Core.Proofs.Apart

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Apart."
