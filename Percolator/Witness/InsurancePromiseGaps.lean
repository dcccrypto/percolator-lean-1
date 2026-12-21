import Percolator.Insurance.Audit.InsuranceCpi

/-!
# Witness: the Insurance Op 1 / Op 2 promises do not bind the money the program moves

`Percolator/Insurance/Audit/InsuranceCpi.lean` states `DepositZeroDilutionAndBooks` (Op 1) and
`WithdrawCashOnlyAndBounds` (Op 2). Each conclusion is restated below as a predicate of the
post-state account map `A` (`*_iff` are `Iff.rfl`, so the restatement is the promise itself).

* `withdraw_blind_when_payout_pos`: when `payout ≠ 0`, the Op 2 conclusion holds for EVERY
  post-state `B`. Nothing says shares are burnt, nothing says what amount the program sends.
* `withdraw_payout_conjuncts_need_no_dispatch`: the payout conjuncts (`payout ≤ floor`,
  `payout ≤ cash`, `delay = 0 → exact`, ratio) hold for any chain state from `burn ≤ S` alone;
  they are facts about the spec function `insWithdrawPayout`, not about `dispatch`.
* `deposit_blind_off_books`: the Op 1 conclusion reads the post-state only at `pool` and
  `receipt`. Any change to the market, the vault, the depositor's token account or any other
  account keeps it true, so the "exact `[8, amount]` CPI to Core" in AUDIT.md story 2 is unstated.
-/
namespace Percolator.Witness.Insurance

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-- Op 2 conclusion, verbatim, with `(runInsCpi ..).accts` abstracted to `A`. -/
def WithdrawAt (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (A : Pubkey → Option ChainAcct) : Prop :=
    ∃ pool receipt owner dex mkt dest mint vault tok core rest,
      ms = pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest ∧
      9 ≤ ix.size ∧
      let burn := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let cash := insWithdrawCash c pool.key mkt.key
      let payout := insWithdrawPayout c pool.key receipt.key mkt.key burn
      owner.key ∈ sg ∧
      (c.acctOrEmpty pool.key).owner = pid ∧
      InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool.key).data.size ∧
      p0.magic = MAGIC_INS_POOL ∧ p0.core = core.key ∧ p0.dex = dex.key ∧
      p0.market = mkt.key ∧ p0.quoteMint = mint.key ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧
      (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat ∧
      r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool.key ∧ r0.owner = owner.key ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ p0.totalShares ∧
      (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) ∧
      (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) ∧
      payout.toNat ≤ floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat ∧
      payout ≤ cash ∧
      (p0.delay = 0 → payout.toNat = floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat) ∧
      (ix.size = 17 → byteArrayReadU64 ix 9 ≤ payout) ∧
      cash.toNat * (p0.totalShares.toNat - burn.toNat) ≤
        (cash.toNat - payout.toNat) * p0.totalShares.toNat ∧
      (payout = 0 →
        (∃ p' r', A pool.key = some p' ∧
          A receipt.key = some r' ∧
          InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
          InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn r0) ∧
        (∀ k, k ≠ pool.key → k ≠ receipt.key → A k = c.accts k))

theorem withdraw_iff : WithdrawCashOnlyAndBounds ↔
    ∀ c pid ms sg ix cpi,
      LocalTxSetup c ms sg ix pid → InsLive c ms →
      0 < ix.size → byteArrayRead ix 0 = 2 →
      insCpiOk c pid ms sg ix cpi = true →
      WithdrawAt c pid ms sg ix (runInsCpi c pid ms sg ix cpi).accts := Iff.rfl

/-- With a positive payout the Op 2 promise is the same for every post-state. -/
theorem withdraw_blind_when_payout_pos (c : Chain) (pid : Pubkey) (sg : List Pubkey)
    (ix : ByteArray) (pool receipt owner dex mkt dest mint vault tok core : TxAccMeta)
    (rest : List TxAccMeta) (A B : Pubkey → Option ChainAcct)
    (hpos : insWithdrawPayout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1) ≠ 0)
    (h : WithdrawAt c pid
      (pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest) sg ix A) :
    WithdrawAt c pid
      (pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest) sg ix B := by
  obtain ⟨pool', receipt', owner', dex', mkt', dest', mint', vault', tok', core', rest', hms, hsz,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, _⟩ := h
  simp only [List.cons.injEq] at hms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hms
  exact ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, rfl, hsz,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, fun h0 => absurd h0 hpos⟩

/-! ### The payout conjuncts are facts about the spec function only -/

def payoutSpec (burn cash S exitCap pending delay : UInt64) : UInt64 :=
  let live := UInt64.ofNat (floorMulDivNat burn.toNat cash.toNat S.toNat)
  let cap :=
    if delay > 0 then UInt64.ofNat (floorMulDivNat burn.toNat exitCap.toNat pending.toNat)
    else 0xFFFFFFFFFFFFFFFF
  if live <= cap then live else cap

theorem fl_le (b C S : Nat) (h : b ≤ S) : floorMulDivNat b C S ≤ C := by
  unfold floorMulDivNat; split
  · exact Nat.zero_le _
  · apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right C h

theorem fl_mul_le (b C S : Nat) : floorMulDivNat b C S * S ≤ b * C := by
  unfold floorMulDivNat; split
  · simp
  · exact Nat.div_mul_le_self _ _

theorem ite_le_left (a b : UInt64) : (if a ≤ b then a else b).toNat ≤ a.toNat := by
  split
  · exact Nat.le_refl _
  · rename_i h; simp only [UInt64.le_iff_toNat_le] at h; omega

/-- Every payout conjunct of `WithdrawCashOnlyAndBounds` (InsuranceCpi.lean:283-288) holds for the
    spec function alone, from `burn ≤ S` (itself a conjunct at :280). No fact about `dispatch` is used. -/
theorem payout_conjuncts_tautology (burn cash S exitCap pending delay : UInt64)
    (hb : burn.toNat ≤ S.toNat) :
    let payout := payoutSpec burn cash S exitCap pending delay
    payout.toNat ≤ floorMulDivNat burn.toNat cash.toNat S.toNat ∧
    payout ≤ cash ∧
    (delay = 0 → payout.toNat = floorMulDivNat burn.toNat cash.toNat S.toNat) ∧
    cash.toNat * (S.toNat - burn.toNat) ≤ (cash.toNat - payout.toNat) * S.toNat := by
  intro payout
  have hfl := fl_le burn.toNat cash.toNat S.toNat hb
  have hcash := cash.toNat_lt_size
  have hlive : (UInt64.ofNat (floorMulDivNat burn.toNat cash.toNat S.toNat)).toNat =
      floorMulDivNat burn.toNat cash.toNat S.toNat := UInt64.toNat_ofNat_of_lt' (by omega)
  have hle : payout.toNat ≤ floorMulDivNat burn.toNat cash.toNat S.toNat := by
    have := ite_le_left (UInt64.ofNat (floorMulDivNat burn.toNat cash.toNat S.toNat))
      (if delay > 0 then UInt64.ofNat (floorMulDivNat burn.toNat exitCap.toNat pending.toNat)
        else 0xFFFFFFFFFFFFFFFF)
    simp only [payout, payoutSpec]; omega
  have hm := fl_mul_le burn.toNat cash.toNat S.toNat
  refine ⟨hle, ?_, ?_, ?_⟩
  · rw [UInt64.le_iff_toNat_le]; exact Nat.le_trans hle hfl
  · intro hd
    simp only [payout, payoutSpec, hd]
    have h0 : ¬ ((0 : UInt64) > 0) := by decide
    simp only [h0, ite_false]
    have : UInt64.ofNat (floorMulDivNat burn.toNat cash.toNat S.toNat) ≤ 0xFFFFFFFFFFFFFFFF := by
      have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 18446744073709551615 := rfl
      have hc : cash.toNat < 18446744073709551616 := cash.toNat_lt_size
      rw [UInt64.le_iff_toNat_le, hlive, hmax]; omega
    simp only [this, ite_true]; exact hlive
  · have h1 : payout.toNat * S.toNat ≤ burn.toNat * cash.toNat :=
      Nat.le_trans (Nat.mul_le_mul_right _ hle) hm
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm cash.toNat burn.toNat, Nat.mul_comm cash.toNat S.toNat]
    omega


theorem insWithdrawPayout_eq (c : Chain) (pool receipt mkt : Pubkey) (burn : UInt64) :
    insWithdrawPayout c pool receipt mkt burn =
      payoutSpec burn (insWithdrawCash c pool mkt)
        (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares
        (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).exitCap
        (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).pending
        (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay := rfl

/-- The 4 payout conjuncts of `WithdrawCashOnlyAndBounds` hold for every `c` without `dispatch`. -/
theorem withdraw_payout_conjuncts_need_no_dispatch (c : Chain) (pool receipt mkt : Pubkey)
    (burn : UInt64)
    (hb : burn.toNat ≤ (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares.toNat) :
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let cash := insWithdrawCash c pool mkt
    let payout := insWithdrawPayout c pool receipt mkt burn
    payout.toNat ≤ floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat ∧
    payout ≤ cash ∧
    (p0.delay = 0 → payout.toNat = floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat) ∧
    cash.toNat * (p0.totalShares.toNat - burn.toNat) ≤
      (cash.toNat - payout.toNat) * p0.totalShares.toNat := by
  intro p0 cash payout
  have h := payout_conjuncts_tautology burn cash p0.totalShares
    (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).exitCap
    (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).pending p0.delay hb
  simpa only [payout, insWithdrawPayout_eq] using h


/-! ### Op 1: the conclusion reads the post-state only at `pool` and `receipt` -/

/-- Op 1 conclusion, verbatim, with `(runInsCpi ..).accts` abstracted to `A`. -/
def DepositAt (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (A : Pubkey → Option ChainAcct) : Prop :=
    ∃ pool receipt owner dex mkt srcTok mint vault tok core rest minted newTotSh p' r',
      ms = pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest ∧
      (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      let amount := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let nav := if p0.kind = 0 then m0.insurance else m0.buffer
      0 < amount ∧ owner.key ∈ sg ∧
      (c.acctOrEmpty pool.key).owner = pid ∧
      InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool.key).data.size ∧
      p0.magic = MAGIC_INS_POOL ∧ p0.core = core.key ∧ p0.dex = dex.key ∧
      p0.market = mkt.key ∧ p0.quoteMint = mint.key ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
      (c.acctOrEmpty mkt.key).owner = core.key ∧
      Market.size.toNat ≤ (c.acctOrEmpty mkt.key).data.size ∧
      m0.magic = MAGIC_MARKET ∧ m0.marketId = p0.marketId ∧ m0.status = STATUS_ACTIVE ∧
      (p0.kind = 0 → m0.insFronted = 0) ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧
      (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat ∧
      (r0.magic = 0 → receipt.key ∈ sg) ∧
      (r0.magic ≠ 0 → r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool.key ∧ r0.owner = owner.key) ∧
      (17 ≤ ix.size → byteArrayReadU64 ix 9 ≤ minted) ∧
      ((p0.totalShares = 0 ∧ DEAD_INS_SHARES < amount ∧
          minted = amount - DEAD_INS_SHARES ∧
          nav.toNat + amount.toNat < 2 ^ 64 ∧ newTotSh = nav + amount) ∨
        (0 < p0.totalShares ∧ 0 < nav ∧ 0 < minted ∧
          minted.toNat = floorMulDivNat amount.toNat p0.totalShares.toNat nav.toNat ∧
          p0.totalShares.toNat + minted.toNat < 2 ^ 64 ∧ newTotSh = p0.totalShares + minted ∧
          minted.toNat * nav.toNat ≤ amount.toNat * p0.totalShares.toNat ∧
          (p0.kind = 0 →
            let cashOut := floorMulDivNat minted.toNat (m0.insurance.toNat + amount.toNat) newTotSh.toNat
            cashOut ≤ amount.toNat ∧
            amount.toNat * newTotSh.toNat < (cashOut + 1) * newTotSh.toNat + m0.insurance.toNat ∧
            (m0.insurance.toNat ≤ newTotSh.toNat → amount.toNat ≤ cashOut + 1)))) ∧
      A pool.key = some p' ∧
      A receipt.key = some r' ∧
      (InsPoolView.readBytes p'.data).totalShares = newTotSh ∧
      (InsReceiptView.readBytes r'.data).shares =
        (if r0.magic = 0 then 0 else r0.shares) + minted

theorem deposit_iff : DepositZeroDilutionAndBooks ↔
    ∀ c pid ms sg ix cpi,
      LocalTxSetup c ms sg ix pid → InsLive c ms →
      0 < ix.size → byteArrayRead ix 0 = 1 →
      insCpiOk c pid ms sg ix cpi = true →
      DepositAt c pid ms sg ix (runInsCpi c pid ms sg ix cpi).accts := Iff.rfl

theorem deposit_blind_off_books (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (pool receipt owner dex mkt srcTok mint vault tok core : TxAccMeta) (rest : List TxAccMeta)
    (A B : Pubkey → Option ChainAcct)
    (hP : B pool.key = A pool.key) (hR : B receipt.key = A receipt.key)
    (h : DepositAt c pid
      (pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest) sg ix A) :
    DepositAt c pid
      (pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest) sg ix B := by
  obtain ⟨pool', receipt', owner', dex', mkt', srcTok', mint', vault', tok', core', rest', minted,
    newTotSh, p', r', hms, hsz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, hp, hr, hps, hrs⟩ := h
  simp only [List.cons.injEq] at hms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hms
  exact ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, minted, newTotSh,
    p', r', rfl, hsz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, hP ▸ hp, hR ▸ hr, hps, hrs⟩

#print axioms withdraw_blind_when_payout_pos
#print axioms withdraw_payout_conjuncts_need_no_dispatch
#print axioms deposit_blind_off_books

end Percolator.Witness.Insurance
