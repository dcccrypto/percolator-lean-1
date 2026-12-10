/-
  Percolator.Verify.TypedChainComposition
  Typed `AccountDb` / `ChainTrace` composition over the compiled `Percolator.Core.dispatch` / `entrypoint`.
-/
import Percolator.Layout
import LeanSVM.Verify
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.ScopedPda
import Percolator.Core.Dispatch

namespace Percolator.Verify.TypedChainComposition

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.MathAuto Percolator
open LeanSVM.Verify.ScopedPda

/-! ## 1. Dispatch-level structure of `Percolator.Core.dispatch` -/

inductive LiveOp where
  | initDex | createMarket | updateOracle | initPortfolio
  | depositCollateral | withdrawCollateral | depositInsurance | withdrawInsurance
  | refreshLeg | trade | liquidate | clearDeadLeg
  | startWindDown | resolveMarket | claimResolved | closeAccount
  | claimReward | setPortfolioMatcher | tradeWithMatcher | depositBuffer | withdrawBuffer
  | refreshLegs | updateOracles
  deriving DecidableEq

def LiveOp.code : LiveOp → UInt8
  | .initDex => IxOp.initDex | .createMarket => IxOp.createMarket
  | .updateOracle => IxOp.updateOracle | .initPortfolio => IxOp.initPortfolio
  | .depositCollateral => IxOp.depositCollateral | .withdrawCollateral => IxOp.withdrawCollateral
  | .depositInsurance => IxOp.depositInsurance | .withdrawInsurance => IxOp.withdrawInsurance
  | .refreshLeg => IxOp.refreshLeg | .trade => IxOp.trade
  | .liquidate => IxOp.liquidate | .clearDeadLeg => IxOp.clearDeadLeg
  | .startWindDown => IxOp.startWindDown | .resolveMarket => IxOp.resolveMarket
  | .claimResolved => IxOp.claimResolved | .closeAccount => IxOp.closeAccount
  | .claimReward => IxOp.claimReward | .setPortfolioMatcher => IxOp.setPortfolioMatcher
  | .tradeWithMatcher => IxOp.tradeWithMatcher | .depositBuffer => IxOp.depositBuffer
  | .withdrawBuffer => IxOp.withdrawBuffer | .refreshLegs => IxOp.refreshLegs
  | .updateOracles => IxOp.updateOracles

section Handlers
open Percolator.Core

def LiveOp.handler : LiveOp → Ptr → SolanaM Unit
  | .initDex => SimpleOps.handleInitDex | .createMarket => SimpleOps.handleCreateMarket
  | .updateOracle => SimpleOps.handleUpdateOracle | .initPortfolio => SimpleOps.handleInitPortfolio
  | .depositCollateral => VaultOps.handleDepositCollateral | .withdrawCollateral => VaultOps.handleWithdrawCollateral
  | .depositInsurance => VaultOps.handleDepositInsurance | .withdrawInsurance => VaultOps.handleWithdrawInsurance
  | .refreshLeg => TradeAndLiqOps.handleRefreshLeg | .trade => TradeAndLiqOps.handleTrade
  | .liquidate => TradeAndLiqOps.handleLiquidate | .clearDeadLeg => TradeAndLiqOps.handleClearDeadLeg
  | .startWindDown => SimpleOps.handleStartWindDown | .resolveMarket => SimpleOps.handleResolveMarket
  | .claimResolved => TradeAndLiqOps.handleClaimResolved | .closeAccount => SimpleOps.handleCloseAccount
  | .claimReward => VaultOps.handleClaimReward | .setPortfolioMatcher => SimpleOps.handleSetPortfolioMatcher
  | .tradeWithMatcher => TradeAndLiqOps.handleTradeWithMatcher
  | .depositBuffer => VaultOps.handleDepositBuffer | .withdrawBuffer => VaultOps.handleWithdrawBuffer
  | .refreshLegs => TradeAndLiqOps.handleRefreshLegs | .updateOracles => SimpleOps.handleUpdateOracles

/-- The route table of `Core.dispatch`, factored out as a pure function of the opcode byte. -/
def route (o : UInt8) (input : Ptr) : SolanaM Unit :=
  if o == IxOp.initDex then SimpleOps.handleInitDex input
  else if o == IxOp.createMarket then SimpleOps.handleCreateMarket input
  else if o == IxOp.updateOracle then SimpleOps.handleUpdateOracle input
  else if o == IxOp.initPortfolio then SimpleOps.handleInitPortfolio input
  else if o == IxOp.depositCollateral then VaultOps.handleDepositCollateral input
  else if o == IxOp.withdrawCollateral then VaultOps.handleWithdrawCollateral input
  else if o == IxOp.depositInsurance then VaultOps.handleDepositInsurance input
  else if o == IxOp.withdrawInsurance then VaultOps.handleWithdrawInsurance input
  else if o == IxOp.refreshLeg then TradeAndLiqOps.handleRefreshLeg input
  else if o == IxOp.trade then TradeAndLiqOps.handleTrade input
  else if o == IxOp.liquidate then TradeAndLiqOps.handleLiquidate input
  else if o == IxOp.clearDeadLeg then TradeAndLiqOps.handleClearDeadLeg input
  else if o == IxOp.startWindDown then SimpleOps.handleStartWindDown input
  else if o == IxOp.resolveMarket then SimpleOps.handleResolveMarket input
  else if o == IxOp.claimResolved then TradeAndLiqOps.handleClaimResolved input
  else if o == IxOp.closeAccount then SimpleOps.handleCloseAccount input
  else if o == IxOp.claimReward then VaultOps.handleClaimReward input
  else if o == IxOp.setPortfolioMatcher then SimpleOps.handleSetPortfolioMatcher input
  else if o == IxOp.tradeWithMatcher then TradeAndLiqOps.handleTradeWithMatcher input
  else if o == IxOp.depositBuffer then VaultOps.handleDepositBuffer input
  else if o == IxOp.withdrawBuffer then VaultOps.handleWithdrawBuffer input
  else if o == IxOp.updateOracles then SimpleOps.handleUpdateOracles input
  else if o == IxOp.refreshLegs then TradeAndLiqOps.handleRefreshLegs input
  else SolanaM.fail PErr.invalidInstruction

private theorem route_step {o : UInt8} (op : LiveOp) {input : Ptr} {rest : SolanaM Unit} {s s' : SvmState}
    (h : (if o == op.code then op.handler input else rest) s = .ok () s')
    (hk : rest s = .ok () s' → ∃ op : LiveOp, o = op.code ∧ op.handler input s = .ok () s') :
    ∃ op : LiveOp, o = op.code ∧ op.handler input s = .ok () s' := by
  by_cases hc : (o == op.code) = true
  · rw [ite_eq_left hc] at h; exact ⟨op, beq_iff_eq.mp hc, h⟩
  · rw [ite_eq_right hc] at h; exact hk h

theorem route_cases {o : UInt8} {input : Ptr} {s s' : SvmState}
    (h : route o input s = .ok () s') : ∃ op : LiveOp, o = op.code ∧ op.handler input s = .ok () s' := by
  unfold route at h
  exact route_step .initDex h fun h => route_step .createMarket h fun h => route_step .updateOracle h fun h =>
    route_step .initPortfolio h fun h => route_step .depositCollateral h fun h =>
    route_step .withdrawCollateral h fun h => route_step .depositInsurance h fun h =>
    route_step .withdrawInsurance h fun h => route_step .refreshLeg h fun h => route_step .trade h fun h =>
    route_step .liquidate h fun h => route_step .clearDeadLeg h fun h => route_step .startWindDown h fun h =>
    route_step .resolveMarket h fun h => route_step .claimResolved h fun h => route_step .closeAccount h fun h =>
    route_step .claimReward h fun h => route_step .setPortfolioMatcher h fun h =>
    route_step .tradeWithMatcher h fun h => route_step .depositBuffer h fun h =>
    route_step .withdrawBuffer h fun h => route_step .updateOracles h fun h =>
    route_step .refreshLegs h fun h => absurd h (by simp)

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s s1 : SvmState} (hm : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  change SolanaM.bind m f s = f a s1; unfold SolanaM.bind; rw [hm]

/-- Deleted / unassigned instruction opcodes: `1`, `3`, `15`, `18`, `20`, and `op ≥ 28`. -/
def isDeadOp (op : UInt8) : Prop := op = 1 ∨ op = 3 ∨ op = 15 ∨ op = 18 ∨ op = 20 ∨ 28 ≤ op.toNat

/-- Exact P&L fixed-point denominator `POS_SCALE * K_SCALE = 10^10`. -/
def chainPnlDenom : Nat := POS_SCALE.toNat * K_SCALE.toNat

private theorem dead_beq_false (op c : UInt8) (hDead : isDeadOp op)
    (hc : c ≠ 1 ∧ c ≠ 3 ∧ c ≠ 15 ∧ c ≠ 18 ∧ c ≠ 20 ∧ c.toNat < 28) : (op == c) = false := by
  rw [beq_eq_false_iff_ne]; rintro rfl
  rcases hDead with rfl | rfl | rfl | rfl | rfl | hge <;> first | exact Nat.not_lt.mpr hge hc.2.2.2.2.2 | simp_all

/-- `Core.dispatch` is `route` applied to the first instruction-data byte. -/
theorem dispatch_eq_route {input : Ptr} {s s1 : SvmState} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1) (hLen : 1 ≤ ix.len.toNat) :
    Percolator.Core.dispatch input s = route (s.readU8 ix.ptr) input s := by
  have hs1 := PureM.parseIxOnly input s _ s1 hParse; subst s1
  unfold Percolator.Core.dispatch; rw [bind_ok hParse]; dsimp only
  have hGe : decide (ix.len ≥ 1) = true := decide_eq_true (le_iff_toNat.mpr hLen)
  rw [bind_ok (require_succeeds _ _ s hGe)]
  rw [bind_ok (by unfold loadU8; rw [u64_add_0]; rfl : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s)]; rfl

theorem dispatch_invalid_opcodes_err {input : Ptr} {s s1 : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    Percolator.Core.dispatch input s = .err PErr.invalidInstruction s := by
  rw [dispatch_eq_route hParse hLen]; unfold route
  repeat (rw [dead_beq_false _ _ hDead (by decide)]; simp only [Bool.false_eq_true, ↓reduceIte])
  rfl

theorem entrypoint_invalid_opcodes_err {input : Ptr} {s s1 : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    Percolator.Core.entrypoint input s = (PErr.invalidInstruction, s) := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry; rw [dispatch_invalid_opcodes_err hParse hLen hDead]

theorem dispatch_empty_ix_err {input : Ptr} {s s1 : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    Percolator.Core.dispatch input s = .err Err.invalidInstructionData s := by
  have hs1 := PureM.parseIxOnly input s _ s1 hParse; subst s1
  unfold Percolator.Core.dispatch; rw [bind_ok hParse]; dsimp only
  have hF : decide (ix.len ≥ 1) = false := decide_eq_false (fun h => hEmpty (le_iff_toNat.mp h))
  unfold SolanaM.require; rw [hF]; rfl

theorem entrypoint_empty_ix_err {input : Ptr} {s s1 : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1) (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    Percolator.Core.entrypoint input s = (Err.invalidInstructionData, s) := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry; rw [dispatch_empty_ix_err hParse hEmpty]

theorem dispatch_ok_exists_op {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') :
    ∃ op : LiveOp, ∃ (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s1 : SvmState),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s1 ∧ 1 ≤ ix.len.toNat ∧
      s.readU8 ix.ptr = op.code ∧ op.handler input s = .ok () s' := by
  have hOk0 := hOk; unfold Percolator.Core.dispatch at hOk0
  obtain ⟨⟨n, acc0, ix, progId⟩, s1, hP, hK⟩ := (bind_ok_iff ..).mp hOk0
  have hs1 := PureM.parseIxOnly input s _ s1 hP; subst s1; dsimp only at hK
  obtain ⟨u, s2, hReq, _⟩ := (bind_ok_iff ..).mp hK
  have hLen := le_iff_toNat.mp (of_decide_eq_true ((require_ok_iff ..).mp hReq).1)
  rw [dispatch_eq_route hP hLen] at hOk
  obtain ⟨op, hCode, hH⟩ := route_cases hOk; exact ⟨op, n, acc0, ix, progId, s, hP, hLen, hCode, hH⟩

theorem entrypoint_of_dispatch_ok {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') : Percolator.Core.entrypoint input s = (0, s') := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry; rw [hOk]

theorem dispatch_cases {input : Ptr} {s s' : SvmState}
    (hOk : Percolator.Core.dispatch input s = .ok () s') :
    ∃ (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ 1 ≤ ix.len.toNat ∧
      ((s.readU8 ix.ptr = IxOp.initDex ∧ SimpleOps.handleInitDex input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.createMarket ∧ SimpleOps.handleCreateMarket input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.updateOracle ∧ SimpleOps.handleUpdateOracle input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.initPortfolio ∧ SimpleOps.handleInitPortfolio input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.depositCollateral ∧ VaultOps.handleDepositCollateral input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.withdrawCollateral ∧ VaultOps.handleWithdrawCollateral input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.depositInsurance ∧ VaultOps.handleDepositInsurance input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.withdrawInsurance ∧ VaultOps.handleWithdrawInsurance input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.refreshLeg ∧ TradeAndLiqOps.handleRefreshLeg input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.trade ∧ TradeAndLiqOps.handleTrade input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.liquidate ∧ TradeAndLiqOps.handleLiquidate input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.clearDeadLeg ∧ TradeAndLiqOps.handleClearDeadLeg input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.startWindDown ∧ SimpleOps.handleStartWindDown input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.resolveMarket ∧ SimpleOps.handleResolveMarket input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.claimResolved ∧ TradeAndLiqOps.handleClaimResolved input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.closeAccount ∧ SimpleOps.handleCloseAccount input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.claimReward ∧ VaultOps.handleClaimReward input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.setPortfolioMatcher ∧ SimpleOps.handleSetPortfolioMatcher input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.tradeWithMatcher ∧ TradeAndLiqOps.handleTradeWithMatcher input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.depositBuffer ∧ VaultOps.handleDepositBuffer input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.withdrawBuffer ∧ VaultOps.handleWithdrawBuffer input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.updateOracles ∧ SimpleOps.handleUpdateOracles input s = .ok () s')
      ∨ (s.readU8 ix.ptr = IxOp.refreshLegs ∧ TradeAndLiqOps.handleRefreshLegs input s = .ok () s')) := by
  obtain ⟨op, n, acc0, ix, progId, s1, hP, hLen, hCode, hH⟩ := dispatch_ok_exists_op hOk
  have hs1 := PureM.parseIxOnly input s _ s1 hP; subst s1
  refine ⟨n, acc0, ix, progId, hP, hLen, ?_⟩
  cases op <;> simp only [LiveOp.code, LiveOp.handler] at hCode hH <;>
    repeat (first | exact ⟨hCode, hH⟩ | exact Or.inl ⟨hCode, hH⟩ | right)

end Handlers

def LiveOp.isOutflow : LiveOp → Bool
  | .withdrawCollateral | .withdrawInsurance | .liquidate | .claimReward | .withdrawBuffer => true
  | _ => false

theorem LiveOp.isOutflow_iff (o : LiveOp) :
    o.isOutflow = true ↔ (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) := by
  cases o <;> simp only [LiveOp.isOutflow, LiveOp.code] <;> decide

/-! ## 2. Account database, typed readers, canonical global invariant -/

abbrev AccountDb := Chain

def dexOf (a : ChainAcct) : Dex := Dex.readBytes a.data
def mktOf (a : ChainAcct) : Market := Market.readBytes a.data
def pflOf (a : ChainAcct) : PortfolioHeader := PortfolioHeader.readBytes a.data
def legOf (a : ChainAcct) (j : Nat) : Leg := portfolioLayout.readSlotBytes a.data j

def IsDexAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = Dex.size.toNat ∧ (dexOf a).magic = MAGIC_DEX
def IsMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = Market.size.toNat ∧ (mktOf a).magic = MAGIC_MARKET
def IsPflAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = portfolioLayout.totalSize.toNat ∧ (pflOf a).magic = MAGIC_PORTFOLIO
def IsRetiredAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ 4 ≤ a.data.size ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED

def legSum (f : Leg → UInt64) (a : ChainAcct) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    if (legOf a j).active = 0 then 0 else (f (legOf a j)).toNat).sum

def PflMmExact (a : ChainAcct) : Prop := (pflOf a).totalLockedMm.toNat = legSum Leg.lockedMm a

def DexBucketsConserved (d : Dex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat

def MktGlobalInv (m : Market) : Prop :=
  m.adlLong ≤ ADL_ONE ∧ m.adlShort ≤ ADL_ONE ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  (m.realizedPool = 0 ∨ m.insFronted = 0) ∧ (m.maxFrontBps = 0 → m.insFronted = 0) ∧
  (m.status = STATUS_RESOLVED → m.resolvedNum.toNat ≤ m.resolvedDen.toNat)

def mktAuthKeys (m : Market) : Pubkey × Pubkey × Pubkey × Pubkey :=
  (m.oracleAuth, m.insuranceAuth, m.bufferAuth, m.rewardRecipient)

structure MarketRules where
  imBps : UInt64
  mmBps : UInt64
  liqFeeBps : UInt64
  tradeFeeBps : UInt64
  maxMoveBps : UInt64
  maxOi : UInt64
  minMm : UInt64
  fundingCfg : UInt64
  maxStaleness : UInt64
  maxFrontBps : UInt16
  deriving DecidableEq

def marketRules (m : Market) : MarketRules where
  imBps := m.imBps; mmBps := m.mmBps; liqFeeBps := m.liqFeeBps; tradeFeeBps := m.tradeFeeBps
  maxMoveBps := m.maxMoveBps; maxOi := m.maxOi; minMm := m.minMm; fundingCfg := m.fundingCfg
  maxStaleness := m.maxStaleness; maxFrontBps := m.maxFrontBps

def mktFrozenFields (m : Market) : (Pubkey × Pubkey × Pubkey × Pubkey) × MarketRules :=
  (mktAuthKeys m, marketRules m)

def TypedChainGlobalInvAt (progId vaultKey : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ dA vA : ChainAcct,
    db.accts dexKey = some dA ∧ IsDexAcct progId dA ∧ (dexOf dA).vaultPda = vaultKey ∧
    DexBucketsConserved (dexOf dA) ∧
    db.accts vaultKey = some vA ∧ vA.isInitSplTokenV1 ∧ vA.splMint = (dexOf dA).quoteMint ∧
    vA.splOwner = vaultKey ∧ vA.splDelegateOpt = 0 ∧ (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat ∧
    (∀ k a, db.accts k = some a → IsMktAcct progId a → (mktOf a).dex = dexKey → MktGlobalInv (mktOf a)) ∧
    (∀ k a, db.accts k = some a → IsPflAcct progId a → (pflOf a).dex = dexKey → PflMmExact a)

def TypedChainGlobalInv (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ progId vaultKey, TypedChainGlobalInvAt progId vaultKey db dexKey

theorem TypedChainGlobalInvAt.toInv {progId vaultKey : Pubkey} {db : AccountDb} {dexKey : Pubkey}
    (h : TypedChainGlobalInvAt progId vaultKey db dexKey) : TypedChainGlobalInv db dexKey := ⟨progId, vaultKey, h⟩

def AuthFrozen (progId dexKey : Pubkey) (c c' : AccountDb) : Prop :=
  (∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
    ∃ dA', c'.accts dexKey = some dA' ∧ IsDexAcct progId dA' ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda = (dexOf dA).vaultPda) ∧
  (∀ k a, c.accts k = some a → IsMktAcct progId a → (mktOf a).dex = dexKey →
    ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct progId a' ∧ (mktOf a').dex = dexKey ∧ mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct progId a')) ∧
  (∀ k a, c.accts k = some a → IsRetiredAcct progId a → ∃ a', c'.accts k = some a' ∧ IsRetiredAcct progId a')

theorem AuthFrozen.refl (progId dexKey : Pubkey) (c : AccountDb) : AuthFrozen progId dexKey c c :=
  ⟨fun dA h hl => ⟨dA, h, hl, rfl, rfl⟩,
   fun _ a h hl hd => ⟨a, h, Or.inl ⟨hl, hd, rfl⟩⟩, fun _ a h hr => ⟨a, h, hr⟩⟩

theorem AuthFrozen.trans {progId dexKey : Pubkey} {c1 c2 c3 : AccountDb}
    (h12 : AuthFrozen progId dexKey c1 c2) (h23 : AuthFrozen progId dexKey c2 c3) :
    AuthFrozen progId dexKey c1 c3 := by
  obtain ⟨d12, m12, r12⟩ := h12; obtain ⟨d23, m23, r23⟩ := h23
  refine ⟨fun dA h hl => let ⟨dA2, h2, hl2, q2, v2⟩ := d12 dA h hl
      let ⟨dA3, h3, hl3, q3, v3⟩ := d23 dA2 h2 hl2; ⟨dA3, h3, hl3, q3.trans q2, v3.trans v2⟩,
    fun k a h hl hd => ?_, fun k a h hr => let ⟨a2, h2, hr2⟩ := r12 k a h hr; r23 k a2 h2 hr2⟩
  obtain ⟨a2, h2, ⟨hl2, hd2, hk2⟩ | hr2⟩ := m12 k a h hl hd
  · obtain ⟨a3, h3, ⟨hl3, hd3, hk3⟩ | hr3⟩ := m23 k a2 h2 hl2 hd2
    · exact ⟨a3, h3, Or.inl ⟨hl3, hd3, hk3.trans hk2⟩⟩
    · exact ⟨a3, h3, Or.inr hr3⟩
  · exact (r23 k a2 h2 hr2).imp fun a3 ⟨h3, hr3⟩ => ⟨h3, Or.inr hr3⟩

/-! ## 3. Typed world, ledger, and the per-handler obligation interface -/

structure TypedWorld where
  progId : Pubkey
  dexKey : Pubkey
  vaultKey : Pubkey
  vaultBump : UInt8
  allowedSigners : Pubkey → Prop
  allowedInboundPdas : Pubkey → Prop
  hVaultOff : ConcreteIsOffCurvePda vaultKey
  hVaultNotInbound : ¬ allowedInboundPdas vaultKey
  hVaultDerived :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes progId) = pubkeyToBytes vaultKey
  vaultSeedDomain : List UInt8 → Prop
  hVaultInDomain : vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump)
  hVaultUnique : DomainScopedPdaUnique vaultSeedDomain progId (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) vaultKey

private def concreteProg : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
private def concreteDex : Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
private def concreteVault : Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩

private def concreteVaultSeeds (bump : UInt8) : List UInt8 := pda3SeedsBytes TAG_DEX_VAULT concreteDex bump

private theorem concreteVault_valid :
    pdaDerive (concreteVaultSeeds 255) (pubkeyToBytes concreteProg) = pubkeyToBytes concreteVault ∧
    ConcreteIsOffCurvePda concreteVault :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private def concreteBumpCheck (bump : UInt8) : Bool :=
  bump == 255 || LeanSVM.Verify.createProgramAddress (concreteVaultSeeds bump) concreteProg != concreteVault

private theorem concreteBumps_checked : (List.range 256).all (fun n => concreteBumpCheck (UInt8.ofNat n)) = true :=
  by decide +kernel

/-- The `ScopedPda` fixture's keys, with the domain extended to all 256 bumps of its DEX.
    The kernel checks the SHA-256 result for every bump in the domain. -/
def concreteTypedWorld : TypedWorld where
  progId := concreteProg
  dexKey := concreteDex
  vaultKey := concreteVault
  vaultBump := 255
  allowedSigners := fun k => k ≠ concreteVault
  allowedInboundPdas := fun k => k ≠ concreteVault
  hVaultOff := concreteVault_valid.2
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := concreteVault_valid.1
  vaultSeedDomain := fun seeds => ∃ bump, seeds = concreteVaultSeeds bump
  hVaultInDomain := ⟨255, rfl⟩
  hVaultUnique := by
    rintro _ ⟨bump, rfl⟩ hDer
    have checked := List.all_eq_true.mp concreteBumps_checked bump.toNat (List.mem_range.mpr bump.toNat_lt)
    rw [UInt8.ofNat_toNat] at checked
    have hKey : LeanSVM.Verify.createProgramAddress (concreteVaultSeeds bump) concreteProg = concreteVault := by
      unfold LeanSVM.Verify.createProgramAddress
      rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
    exact congrArg concreteVaultSeeds (by simpa [concreteBumpCheck, hKey] using checked)

theorem concreteTypedWorld_vault_ne_dex : concreteTypedWorld.vaultKey ≠ concreteTypedWorld.dexKey := by decide

namespace TypedWorld
variable (w : TypedWorld)

abbrev isOffCurve (_w : TypedWorld) : IsOffCurvePda := ConcreteIsOffCurvePda

theorem vaultPdaTargetSeedUnique (otherKey : Pubkey) (otherBump : UInt8)
    (hDomain : w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump))
    (hEq : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes w.progId) =
           pubkeyToBytes w.vaultKey) :
    otherKey = w.dexKey ∧ otherBump = w.vaultBump :=
  (pda3_domain_scoped_unique w.hVaultUnique hDomain hEq).2

/-- The DEX in slot zero supplies the seed key in each compiled vault outflow.
    Covering its bumps lets the wire proofs use the seed recovered from the signed CPI. -/
def VaultSeedScope (o : LiveOp) (metas : List TxAccMeta) : Prop :=
  o.isOutflow = true → ∀ (hi : 0 < metas.length) (bump : UInt8),
    w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT (metas[0]'hi).key bump)

/-- Scope for the successful dispatch of the serialized instruction. -/
def TxVaultScope (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (o : LiveOp) (post : SvmState), byteArrayRead ix 0 = o.code →
    Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post →
    w.VaultSeedScope o metas

theorem vaultKey_not_mem_signers {signers : List Pubkey}
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers) :
    w.vaultKey ∉ signers := by
  intro hMem; rcases hSig w.vaultKey hMem with ⟨_, hOn⟩ | ⟨hIn, _⟩
  · exact hOn w.hVaultOff
  · exact w.hVaultNotInbound hIn

abbrev Step : AccountDb → AccountDb → List Pubkey → Prop :=
  ProgramAgaveStep w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
    w.allowedSigners w.allowedInboundPdas (fun _ => True)
abbrev AgaveTrace : AccountDb → AccountDb → Prop :=
  ProgramAgaveTrace w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
    w.allowedSigners w.allowedInboundPdas (fun _ => True)
abbrev Inv (c : AccountDb) : Prop := TypedChainGlobalInvAt w.progId w.vaultKey c w.dexKey
abbrev Frozen (c c' : AccountDb) : Prop := AuthFrozen w.progId w.dexKey c c'

def vaultBal (c : AccountDb) : Nat := (dexOf (c.acctOrEmpty w.dexKey)).vaultBalance.toNat
def splBal (c : AccountDb) : Nat := (c.acctOrEmpty w.vaultKey).splAmount.toNat
def liabilities (c : AccountDb) : Nat :=
  let d := dexOf (c.acctOrEmpty w.dexKey)
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat + d.totalRewards.toNat + d.totalBuffer.toNat
end TypedWorld

theorem concreteTypedWorld_vaultSeedScope {o : LiveOp} {first : TxAccMeta} {rest : List TxAccMeta}
    (hKey : first.key = concreteTypedWorld.dexKey) : concreteTypedWorld.VaultSeedScope o (first :: rest) :=
  fun _ _ bump => ⟨bump, by change pda3SeedsBytes TAG_DEX_VAULT first.key bump = _; rw [hKey]; rfl⟩

inductive StepKind where | idle | live (o : LiveOp)

def StepKind.isOutflow : StepKind → Bool | .idle => false | .live o => o.isOutflow

def StepFacts (w : TypedWorld) (k : StepKind) (c c' : AccountDb) : Prop :=
  w.Inv c' ∧ w.Frozen c c' ∧ w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
  (k.isOutflow = false → w.splBal c ≤ w.splBal c')

def HandlerPres (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    w.VaultSeedScope o metas →
    StepFacts w (.live o) c (commitTx c metas signers sPost)

structure SimpleOpsPres (w : TypedWorld) : Prop where
  initDex : HandlerPres w .initDex
  createMarket : HandlerPres w .createMarket
  updateOracle : HandlerPres w .updateOracle
  initPortfolio : HandlerPres w .initPortfolio
  startWindDown : HandlerPres w .startWindDown
  resolveMarket : HandlerPres w .resolveMarket
  closeAccount : HandlerPres w .closeAccount
  setPortfolioMatcher : HandlerPres w .setPortfolioMatcher

structure VaultOpsPres (w : TypedWorld) : Prop where
  depositCollateral : HandlerPres w .depositCollateral
  withdrawCollateral : HandlerPres w .withdrawCollateral
  depositInsurance : HandlerPres w .depositInsurance
  withdrawInsurance : HandlerPres w .withdrawInsurance
  claimReward : HandlerPres w .claimReward
  depositBuffer : HandlerPres w .depositBuffer
  withdrawBuffer : HandlerPres w .withdrawBuffer

structure TradeOpsPres (w : TypedWorld) : Prop where
  refreshLeg : HandlerPres w .refreshLeg
  trade : HandlerPres w .trade
  liquidate : HandlerPres w .liquidate
  clearDeadLeg : HandlerPres w .clearDeadLeg
  claimResolved : HandlerPres w .claimResolved
  tradeWithMatcher : HandlerPres w .tradeWithMatcher
  refreshLegs : HandlerPres w .refreshLegs

structure WaveHandlers (w : TypedWorld) : Prop where
  simple : SimpleOpsPres w
  vault : VaultOpsPres w
  trade : TradeOpsPres w
  /-- Op 27 batched oracle update (a `Core.SimpleOps` handler, proved in `TypedUpdateOraclesWire`). -/
  updateOracles : HandlerPres w .updateOracles

theorem WaveHandlers.get {w : TypedWorld} (H : WaveHandlers w) (o : LiveOp) : HandlerPres w o :=
  match o with
  | .initDex => H.simple.initDex | .createMarket => H.simple.createMarket
  | .updateOracle => H.simple.updateOracle | .initPortfolio => H.simple.initPortfolio
  | .depositCollateral => H.vault.depositCollateral | .withdrawCollateral => H.vault.withdrawCollateral
  | .depositInsurance => H.vault.depositInsurance | .withdrawInsurance => H.vault.withdrawInsurance
  | .refreshLeg => H.trade.refreshLeg | .trade => H.trade.trade
  | .liquidate => H.trade.liquidate | .clearDeadLeg => H.trade.clearDeadLeg
  | .startWindDown => H.simple.startWindDown | .resolveMarket => H.simple.resolveMarket
  | .claimResolved => H.trade.claimResolved | .closeAccount => H.simple.closeAccount
  | .claimReward => H.vault.claimReward | .setPortfolioMatcher => H.simple.setPortfolioMatcher
  | .tradeWithMatcher => H.trade.tradeWithMatcher | .depositBuffer => H.vault.depositBuffer
  | .withdrawBuffer => H.vault.withdrawBuffer | .refreshLegs => H.trade.refreshLegs
  | .updateOracles => H.updateOracles

/-! ## 4. Environment steps (`tick`, `externalTx`) preserve everything outright -/

private theorem magic_zero_of_allZero {a : ChainAcct}
    (hZ : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) : byteArrayReadU32 a.data 0 = 0 := by
  have hb : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j =>
    if hj : j < a.data.size then hZ j hj else by unfold byteArrayRead; simp [hj]
  unfold byteArrayReadU32; rw [hb 0, hb 1, hb 2, hb 3]; decide

theorem ext_backtrack {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb} (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    {k : Pubkey} {a2 : ChainAcct} (h2 : c'.accts k = some a2) (hOwn2 : a2.owner = w.progId)
    (hMag : byteArrayReadU32 a2.data 0 ≠ 0) :
    ∃ a1 lam', c.accts k = some a1 ∧ a1.owner = w.progId ∧ a2 = { a1 with lamports := lam' } := by
  cases h1 : c.accts k with
  | none => exact absurd (magic_zero_of_allZero (hExt.assignZeroInit w.progId k a2 hNe.symm (Or.inl h1) h2 hOwn2)) hMag
  | some a1 =>
    by_cases hOwn1 : a1.owner = w.progId
    · obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hOwn1
      rw [hPost] at h2; cases h2; exact ⟨a1, lam', rfl, hOwn1, rfl⟩
    · exact absurd (magic_zero_of_allZero (hExt.assignZeroInit w.progId k a2 hNe.symm
        (Or.inr ⟨a1, h1, hOwn1⟩) h2 hOwn2)) hMag

private theorem acctOrEmpty_of_some {c : AccountDb} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by unfold Chain.acctOrEmpty; rw [h]

theorem stepFacts_of_accts_eq {w : TypedWorld} {c c' : AccountDb} (hAccts : c'.accts = c.accts)
    (hInv : w.Inv c) : StepFacts w .idle c c' := by
  have hAO : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := fun k => by unfold Chain.acctOrEmpty; rw [hAccts]
  have hS : w.splBal c' = w.splBal c := by unfold TypedWorld.splBal; rw [hAO]
  have hV : w.vaultBal c' = w.vaultBal c := by unfold TypedWorld.vaultBal; rw [hAO]
  refine ⟨by unfold TypedWorld.Inv TypedChainGlobalInvAt at hInv ⊢; rw [hAccts]; exact hInv, ?_,
    by omega, fun _ => by omega⟩
  exact ⟨fun dA h hl => ⟨dA, hAccts ▸ h, hl, rfl, rfl⟩, fun _ a h hl hd => ⟨a, hAccts ▸ h, Or.inl ⟨hl, hd, rfl⟩⟩,
    fun _ a h hr => ⟨a, hAccts ▸ h, hr⟩⟩

theorem stepFacts_of_external {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (hInv : w.Inv c) : StepFacts w .idle c c' := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := hInv
  have hEff := agaveExternalIxStep_to_agaveExternalEffects hNe hExt
  obtain ⟨lamD, _, hD'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt hD hDl.1
  obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', _, hAmt⟩ :=
    hEff.2.2.1 w.vaultKey vA hV hVi (Or.inl ⟨by rw [hOwn]; exact w.hVaultOff, hOwn⟩) (Or.inl hDel)
  have hVb : w.vaultBal c' = w.vaultBal c := by
    unfold TypedWorld.vaultBal; rw [acctOrEmpty_of_some hD', acctOrEmpty_of_some hD]; rfl
  have hSb : w.splBal c' = vA'.splAmount.toNat := by unfold TypedWorld.splBal; rw [acctOrEmpty_of_some hV']
  have hSb0 : w.splBal c = vA.splAmount.toNat := by unfold TypedWorld.splBal; rw [acctOrEmpty_of_some hV]
  have hmk : MAGIC_MARKET ≠ 0 := by decide
  have hpf : MAGIC_PORTFOLIO ≠ 0 := by decide
  refine ⟨⟨{ dA with lamports := lamD }, vA', hD', hDl, hVk, hBk, hV', hVi',
      hMint'.trans hMint, hOwn'.trans hOwn, hDel'.trans hDel, Nat.le_trans hBack hAmt,
      (fun k a2 h2 hl hd => by
        obtain ⟨a1, _, h1, _, rfl⟩ := ext_backtrack hNe hExt h2 hl.1 (fun h => hmk (hl.2.2.symm.trans h))
        exact hMk k a1 h1 hl hd),
      (fun k a2 h2 hl hd => by
        obtain ⟨a1, _, h1, _, rfl⟩ := ext_backtrack hNe hExt h2 hl.1 (fun h => hpf (hl.2.2.symm.trans h))
        exact hPf k a1 h1 hl hd)⟩,
    ⟨fun dA2 h hl => by rw [hD] at h; cases h; exact ⟨_, hD', hDl, rfl, rfl⟩,
     fun k a h hl hd => let ⟨_, _, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h hl.1
       ⟨_, h', Or.inl ⟨hl, hd, rfl⟩⟩,
     fun k a h hr => let ⟨_, _, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h hr.1; ⟨_, h', hr⟩⟩,
    by omega, fun _ => by omega⟩

/-! ## 5. Typed chain steps and the labelled multi-transaction trace -/

inductive TypedChainStep (w : TypedWorld) : StepKind → AccountDb → AccountDb → Prop where
  | tick {c c' : AccountDb} (hAccts : c'.accts = c.accts) : TypedChainStep w .idle c c'
  | external {c c' : AccountDb} (ext : Pubkey) (hNe : ext ≠ w.progId)
      (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
      TypedChainStep w .idle c c'
  | failed (c : AccountDb) : TypedChainStep w .idle c c
  | live (o : LiveOp) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (sPost : SvmState)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (hScope : w.VaultSeedScope o metas) :
      TypedChainStep w (.live o) c (commitTx c metas signers sPost)

theorem typed_of_exec (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi) :
    ∃ k, TypedChainStep w k c (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) := by
  unfold executeChainTxnWithCpi; dsimp only
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
  | err _ _ => exact ⟨.idle, .failed c⟩
  | ok u sPost =>
    cases u
    obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op hR
    have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId hCpi hB
    have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8, UInt64.ofNat ix.size⟩ :=
      congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
    subst slice
    have hFit : 0 < ix.size := by
      change 1 ≤ (UInt64.ofNat ix.size).toNat at hLen
      exact Nat.lt_of_lt_of_le hLen (Nat.mod_le ..)
    have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix w.progId hB 0 hFit
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
    have hOp : byteArrayRead ix 0 = op.code := hByte.symm.trans hCode
    exact ⟨.live op, .live op c metas signers ix hCpi sPost hB hPol hSign hH (hScope op sPost hOp hR)⟩

/-- Scope certificates for the individual steps of a raw Agave trace. -/
inductive VaultScopedStep (w : TypedWorld) : {c c' : AccountDb} → {sg : List Pubkey} → w.Step c c' sg → Prop where
  | tick {c c' : AccountDb} (hSlot) (hAccts) :
      VaultScopedStep w (ProgramAgaveStep.tick (c := c) (c' := c') hSlot hAccts)
  | external {c c' : AccountDb} (ext hNe) (hExt) :
      VaultScopedStep w (ProgramAgaveStep.externalTx (c := c) (c' := c') ext hNe hExt)
  | targetTx {c metas sg ix} (hB) (hSign) (scope : w.TxVaultScope c metas sg ix defaultCpiHandler) :
      VaultScopedStep w (ProgramAgaveStep.targetTx c metas sg ix hB hSign)
  | inboundCpi {c metas sg ix} (hB) (hSign) (scope : w.TxVaultScope c metas sg ix defaultCpiHandler) :
      VaultScopedStep w (ProgramAgaveStep.inboundCpi c metas sg ix hB hSign)
  | matcherTx {c metas sg ix hCpi} (hPol hGuard hB hSign) (scope : w.TxVaultScope c metas sg ix hCpi) :
      VaultScopedStep w (ProgramAgaveStep.matcherTx c metas sg ix hCpi hPol hGuard hB hSign)

theorem VaultScopedStep.typed {w : TypedWorld} {c c' : AccountDb} {sg : List Pubkey}
    {h : w.Step c c' sg} (scope : VaultScopedStep w h) : ∃ k, TypedChainStep w k c c' := by
  cases scope with
  | tick _ hAccts => exact ⟨.idle, .tick hAccts⟩
  | external ext hNe hExt => exact ⟨.idle, .external ext hNe hExt⟩
  | targetTx hB hSign hScope =>
    exact typed_of_exec w hB (defaultCpiHandler_satisfies_cpiPolicyAgave _) (fun k hk => Or.inl (hSign k hk)) hScope
  | inboundCpi hB hSign hScope =>
    exact typed_of_exec w hB (defaultCpiHandler_satisfies_cpiPolicyAgave _) hSign hScope
  | matcherTx hPol _ hB hSign hScope => exact typed_of_exec w hB hPol hSign hScope

/-- The outflow seed domain covers the transaction slots along this Agave execution. -/
inductive VaultScopedTrace (w : TypedWorld) : {c c' : AccountDb} → w.AgaveTrace c c' → Prop where
  | refl (c : AccountDb) : VaultScopedTrace w (ProgramAgaveTrace.refl c)
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} {tr : w.AgaveTrace c0 c1} {h : w.Step c1 c2 sg}
      (pre : VaultScopedTrace w tr) (scope : VaultScopedStep w h) :
      VaultScopedTrace w (ProgramAgaveTrace.step tr h)

theorem TypedChainStep.facts {w : TypedWorld} (H : WaveHandlers w) {k : StepKind}
    {c c' : AccountDb} (h : TypedChainStep w k c c') (hInv : w.Inv c) : StepFacts w k c c' := by
  cases h with
  | tick hAccts => exact stepFacts_of_accts_eq hAccts hInv
  | external ext hNe hExt => exact stepFacts_of_external hNe hExt hInv
  | failed => exact stepFacts_of_accts_eq rfl hInv
  | live o c metas signers ix hCpi sPost hB hPol hSign hRun hScope =>
    exact H.get o c metas signers ix hCpi sPost hB hInv hPol hSign hRun hScope

structure StepRec where
  kind : StepKind
  pre : AccountDb
  post : AccountDb

inductive TypedChainTrace (w : TypedWorld) : List StepRec → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : TypedChainTrace w [] c c
  | step {log : List StepRec} {c0 c1 c2 : AccountDb} {k : StepKind}
      (tr : TypedChainTrace w log c0 c1) (h : TypedChainStep w k c1 c2) :
      TypedChainTrace w (log ++ [⟨k, c1, c2⟩]) c0 c2

theorem TypedChainTrace.of_programAgaveTrace {w : TypedWorld} {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (h : VaultScopedTrace w tr) :
    ∃ log, TypedChainTrace w log c0 cN := by
  induction h with
  | refl => exact ⟨[], .refl _⟩
  | step _ hs ih => obtain ⟨_, htr⟩ := ih; obtain ⟨_, hk⟩ := hs.typed; exact ⟨_, htr.step hk⟩

theorem typedChainTrace_facts {w : TypedWorld} (H : WaveHandlers w) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN ∧ (∀ r ∈ log, w.Inv r.pre ∧ StepFacts w r.kind r.pre r.post) ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _, fun _ hr => absurd hr (List.not_mem_nil), Nat.le_refl _⟩
  | step _ h ih =>
    obtain ⟨hI, hF, hL, hS⟩ := ih h0; obtain ⟨hI', hF', hS', hO'⟩ := h.facts H hI
    refine ⟨hI', hF.trans hF', fun r hr => ?_, by omega⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hL r hr
    · rw [List.mem_singleton] at hr; subst hr; exact ⟨hI, hI', hF', hS', hO'⟩

/-! ## 6. Top-level protocol security theorems -/

theorem TypedWorld.inv_ledger {w : TypedWorld} {c : AccountDb} (h : w.Inv c) :
    w.liabilities c = w.vaultBal c ∧ w.vaultBal c ≤ w.splBal c := by
  obtain ⟨dA, vA, hD, _, _, hBk, hV, _, _, _, _, hBack, _, _⟩ := h
  unfold TypedWorld.liabilities TypedWorld.vaultBal TypedWorld.splBal
  rw [acctOrEmpty_of_some hD, acctOrEmpty_of_some hV]; exact ⟨hBk, hBack⟩

theorem typedChainTrace_preserves_globalInv {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.Frozen c0 cN :=
  let h := typedChainTrace_facts H tr h0; ⟨h.1, h.1.toInv, h.2.1⟩

theorem programAgaveTrace_preserves_globalInv {w : TypedWorld} (H : WaveHandlers w) {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (hScope : VaultScopedTrace w tr) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN :=
  let ⟨_, htr⟩ := TypedChainTrace.of_programAgaveTrace hScope
  let h := typedChainTrace_preserves_globalInv H htr h0; ⟨h.1, h.2.2⟩

theorem typedChainTrace_vault_never_insolvent {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 :=
  let h := typedChainTrace_facts H tr h0; ⟨(TypedWorld.inv_ledger h.1).1, (TypedWorld.inv_ledger h.1).2, h.2.2.2⟩

theorem typedChainTrace_no_unauthorized_outflow {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
      ∃ o : LiveOp, r.kind = .live o ∧ (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) := by
  intro r hr hlt; have hF := ((typedChainTrace_facts H tr h0).2.2.1 r hr).2
  cases hk : r.kind with
  | idle => rw [hk] at hF; exact absurd (hF.2.2.2 rfl) (Nat.not_le.mpr hlt)
  | live o =>
    refine ⟨o, rfl, (LiveOp.isOutflow_iff o).mp (Classical.byContradiction fun ho => ?_)⟩
    rw [hk] at hF; exact absurd (hF.2.2.2 (by simpa [StepKind.isOutflow] using ho)) (Nat.not_le.mpr hlt)

theorem typedChainTrace_steps {w : TypedWorld} {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) : ∀ r ∈ log, TypedChainStep w r.kind r.pre r.post := by
  induction tr with
  | refl => intro _ hr; exact absurd hr List.not_mem_nil
  | step _ h ih =>
    intro r hr; rcases List.mem_append.mp hr with hr | hr
    · exact ih r hr
    · rw [List.mem_singleton] at hr; subst hr; exact h

theorem typedChainTrace_forall_steps {w : TypedWorld} (H : WaveHandlers w)
    {P : StepKind → AccountDb → AccountDb → Prop}
    (hP : ∀ k c c', w.Inv c → TypedChainStep w k c c' → P k c c')
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, P r.kind r.pre r.post := fun r hr =>
  hP _ _ _ ((typedChainTrace_facts H tr h0).2.2.1 r hr).1 (typedChainTrace_steps tr r hr)

/-! ### Closed ledger (`bounty_not_claimable`) -/

def TypedWorld.recIn (w : TypedWorld) (r : StepRec) : Nat := w.splBal r.post - w.splBal r.pre
def TypedWorld.recAuth (w : TypedWorld) (r : StepRec) : Nat :=
  if r.kind.isOutflow then w.splBal r.pre - w.splBal r.post else 0
def TypedWorld.recUnauth (w : TypedWorld) (r : StepRec) : Nat :=
  if r.kind.isOutflow then 0 else w.splBal r.pre - w.splBal r.post

theorem typedChainTrace_ledger_telescopes {w : TypedWorld} {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) :
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum =
      w.splBal c0 + (log.map w.recIn).sum := by
  induction tr with
  | refl => simp
  | step _ _ ih =>
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, TypedWorld.recIn, TypedWorld.recAuth, TypedWorld.recUnauth] at ih ⊢
    split <;> omega

private theorem sum_eq_zero_of_forall {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with | nil => rfl | cons a l ih =>
    rw [List.sum_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem typedChainTrace_bounty_not_claimable {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum = w.splBal c0 + (log.map w.recIn).sum ∧
    (log.map w.recUnauth).sum = 0 ∧ (log.map w.recAuth).sum + w.vaultBal cN ≤ (log.map w.recIn).sum + w.vaultBal c0 ∧
    (w.vaultBal c0 = 0 → (log.map w.recAuth).sum + w.liabilities cN ≤ (log.map w.recIn).sum) := by
  obtain ⟨hI, _, hL, hS⟩ := typedChainTrace_facts H tr h0
  have hTel := typedChainTrace_ledger_telescopes tr
  have hUn : (log.map w.recUnauth).sum = 0 := sum_eq_zero_of_forall fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have hf := (hL r hr).2.2.2.2
    unfold TypedWorld.recUnauth; by_cases ho : r.kind.isOutflow = true
    · simp [ho]
    · have := hf (by simpa using ho); simp only [ho, Bool.false_eq_true, ↓reduceIte]; omega
  have hLed := TypedWorld.inv_ledger hI
  exact ⟨hI, hLed.1, hLed.2, hTel, hUn, by omega, fun hz => by omega⟩

theorem late_floor_arith (I F S amt bps minted S' I' : Nat)
    (hCap : F * 10_000 ≤ (I + F) * bps) (hS : 0 < S)
    (hm : minted = mulDivNat amt S (I + F)) (hS' : S' = S + minted) (hI' : I' = I + amt) :
    F * 10_000 ≤ (I' + F) * bps ∧ (I' + F) * (10_000 - bps) ≤ I' * 10_000 ∧
    (I + F) * S' ≤ (I' + F) * S ∧ I * S' ≤ I' * S ∧
    (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤ (minted * I') / S' := by
  subst hI' hS'
  have hMul : (I + F) * minted ≤ amt * S := by rw [hm, Nat.mul_comm]; exact mulDivNat_mul_le amt S (I + F)
  have hCap1 := Nat.le_trans hCap (Nat.mul_le_mul_right bps (by omega : I + F ≤ I + amt + F))
  have hFloor : (I + amt + F) * (10_000 - bps) ≤ (I + amt) * 10_000 := by rw [Nat.mul_sub]; omega
  have hComb : (I + F) * (S + minted) ≤ (I + amt + F) * S := by
    have h := share_deposit_nav_monotone amt (I + F) S; dsimp only at h
    rwa [← hm, show I + F + amt = I + amt + F by omega] at h
  have hCash : I * (S + minted) ≤ (I + amt) * S := by
    have := Nat.mul_le_mul_right minted (by omega : I ≤ I + F); rw [Nat.mul_add, Nat.add_mul]; omega
  have hMain : (10_000 - bps) * (minted * (I + F)) * (S + minted) ≤ 10_000 * (minted * (I + amt)) * S := calc
    _ = minted * ((I + F) * (S + minted)) * (10_000 - bps) := by ac_rfl
    _ ≤ minted * ((I + amt + F) * S) * (10_000 - bps) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hComb)
    _ = minted * S * ((I + amt + F) * (10_000 - bps)) := by ac_rfl
    _ ≤ minted * S * ((I + amt) * 10_000) := Nat.mul_le_mul_left _ hFloor
    _ = _ := by ac_rfl
  refine ⟨hCap1, hFloor, hComb, hCash, ?_⟩
  rw [← Nat.mul_div_mul_right _ _ (by omega : 0 < S + minted)]
  calc (minted * (I + F) * (10_000 - bps) * (S + minted)) / (10_000 * S * (S + minted))
      ≤ (10_000 * (minted * (I + amt)) * S) / (10_000 * S * (S + minted)) :=
          Nat.div_le_div_right (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hMain)
    _ = (minted * (I + amt)) / (S + minted) := by
          rw [show 10_000 * (minted * (I + amt)) * S = 10_000 * S * (minted * (I + amt)) by ac_rfl]
          exact Nat.mul_div_mul_left _ _ (by omega)

/-! ### Late-depositor insurance floor (`T11` / `ProRata`) wired into the trace -/

def InsDepositShape (w : TypedWorld) (c c' : AccountDb) : Prop :=
  ∀ k a a', c.accts k = some a → c'.accts k = some a' → IsMktAcct w.progId a →
    (mktOf a).dex = w.dexKey → IsMktAcct w.progId a' →
    ∃ amt : Nat, (mktOf a').insurance.toNat = (mktOf a).insurance.toNat + amt ∧
      (mktOf a').insFronted = (mktOf a).insFronted ∧ (mktOf a').maxFrontBps = (mktOf a).maxFrontBps

def HandlerInsDeposit (w : TypedWorld) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    LiveOp.handler .depositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    InsDepositShape w c (commitTx c metas signers sPost)

def LateDepositorFloor (w : TypedWorld) (c c' : AccountDb) : Prop :=
  ∀ k a a', c.accts k = some a → c'.accts k = some a' → IsMktAcct w.progId a →
    (mktOf a).dex = w.dexKey → IsMktAcct w.progId a' →
    ∀ S : Nat, 0 < S →
    (mktOf a).insFronted.toNat * 10_000 ≤
      ((mktOf a).insurance.toNat + (mktOf a).insFronted.toNat) * (mktOf a).maxFrontBps.toNat →
    ∀ minted S' : Nat,
      minted = mulDivNat ((mktOf a').insurance.toNat - (mktOf a).insurance.toNat) S
        ((mktOf a).insurance.toNat + (mktOf a).insFronted.toNat) → S' = S + minted →
    let I := (mktOf a).insurance.toNat; let F := (mktOf a).insFronted.toNat
    let I' := (mktOf a').insurance.toNat; let bps := (mktOf a).maxFrontBps.toNat
    F * 10_000 ≤ (I' + F) * bps ∧ (I' + F) * (10_000 - bps) ≤ I' * 10_000 ∧
    (I + F) * S' ≤ (I' + F) * S ∧ I * S' ≤ I' * S ∧
    (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤ (minted * I') / S'

theorem lateDepositorFloor_of_shape {w : TypedWorld} {c c' : AccountDb}
    (hShape : InsDepositShape w c c') : LateDepositorFloor w c c' := by
  intro k a a' hGet hGet' hL hD hL' S hS hCap minted S' hm hS'
  obtain ⟨amt, hI, _, _⟩ := hShape k a a' hGet hGet' hL hD hL'
  rw [show (mktOf a').insurance.toNat - (mktOf a).insurance.toNat = amt by omega] at hm
  exact late_floor_arith _ _ S amt _ minted S' _ hCap hS hm hS' hI

theorem typedChainTrace_late_depositor_ins_floor {w : TypedWorld} (H : WaveHandlers w)
    (hIns : HandlerInsDeposit w) {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, r.kind = .live .depositInsurance → LateDepositorFloor w r.pre r.post :=
  fun r hr hk => typedChainTrace_forall_steps H (P := fun k c c' => k = .live .depositInsurance →
    LateDepositorFloor w c c') (fun k c c' hInv hStep hk => by
      cases hStep with
      | live o c metas signers ix hCpi sPost hB hPol hSign hRun _ =>
        cases hk; exact lateDepositorFloor_of_shape (hIns c metas signers ix hCpi sPost hB hInv hPol hSign hRun)
      | _ => cases hk) tr h0 r hr hk

/-! ## 7. Non-saturation of the biased `K_side` index under an honest keeper -/

def kSideOf (m : Market) (side : UInt8) : Nat := if side == SIDE_LONG then m.kLong.toNat else m.kShort.toNat

def TypedNoSatLoss (w : TypedWorld) (c : AccountDb) : Prop :=
  ∀ k m, c.accts k = some m → IsMktAcct w.progId m → (mktOf m).dex = w.dexKey → (mktOf m).status = STATUS_ACTIVE →
    ∀ pk p j, c.accts pk = some p → IsPflAcct w.progId p → (pflOf p).dex = w.dexKey →
      j < MAX_LEGS.toNat → (legOf p j).active ≠ 0 → (legOf p j).market = k →
      (legOf p j).side ≠ SIDE_FLAT → 0 < (legOf p j).rawBasis.toNat →
      kSideOf (mktOf m) (legOf p j).side < (legOf p j).entryK.toNat →
      (legOf p j).rawBasis.toNat * ((legOf p j).entryK.toNat - kSideOf (mktOf m) (legOf p j).side)
        ≤ (UInt64.size - 1) * chainPnlDenom

theorem kUpdate64_move_le (k : UInt64) (isPos : Bool) (delta : UInt64) (hk : k.toNat ≤ K_MAX.toNat) :
    (kUpdate64 k isPos delta K_MAX).toNat ≤ K_MAX.toNat ∧
    k.toNat ≤ (kUpdate64 k isPos delta K_MAX).toNat + delta.toNat ∧
    (kUpdate64 k isPos delta K_MAX).toNat ≤ k.toNat + delta.toNat := by
  refine ⟨kUpdate64_in_bounds k isPos delta K_MAX hk, ?_⟩
  unfold kUpdate64; cases isPos <;> simp [kSubClamped64_toNat, kAddClamped64_toNat] <;> omega

def kSeq (k0 : UInt64) (steps : List (Bool × UInt64)) : UInt64 :=
  steps.foldl (fun k s => kUpdate64 k s.1 s.2 K_MAX) k0

theorem kSeq_drift (δ : Nat) :
    ∀ (steps : List (Bool × UInt64)) (k0 : UInt64), k0.toNat ≤ K_MAX.toNat →
      (∀ s ∈ steps, s.2.toNat ≤ δ) →
      (kSeq k0 steps).toNat ≤ K_MAX.toNat ∧
      k0.toNat ≤ (kSeq k0 steps).toNat + steps.length * δ ∧
      (kSeq k0 steps).toNat ≤ k0.toNat + steps.length * δ
  | [], k0, hk, _ => ⟨hk, by simp [kSeq], by simp [kSeq]⟩
  | s :: t, k0, hk, hδ => by
    have hs := kUpdate64_move_le k0 s.1 s.2 hk; have hsδ := hδ s (List.mem_cons_self ..)
    have ⟨r1, r2, r3⟩ := kSeq_drift δ t _ hs.1 (fun x hx => hδ x (List.mem_cons_of_mem _ hx))
    have hEq : kSeq k0 (s :: t) = kSeq (kUpdate64 k0 s.1 s.2 K_MAX) t := rfl
    rw [hEq, List.length_cons, Nat.add_mul, Nat.one_mul]; exact ⟨r1, by omega, by omega⟩

def AllLegs (w : TypedWorld) (Q : Market → Leg → Prop) (c : AccountDb) : Prop :=
  ∀ k m, c.accts k = some m → IsMktAcct w.progId m → (mktOf m).dex = w.dexKey → (mktOf m).status = STATUS_ACTIVE →
    ∀ pk p j, c.accts pk = some p → IsPflAcct w.progId p → (pflOf p).dex = w.dexKey →
      j < MAX_LEGS.toNat → (legOf p j).active ≠ 0 → (legOf p j).market = k →
      (legOf p j).side ≠ SIDE_FLAT → 0 < (legOf p j).rawBasis.toNat → Q (mktOf m) (legOf p j)

def TypedKDrift (w : TypedWorld) (B : Nat) : AccountDb → Prop :=
  AllLegs w fun m l => l.rawBasis.toNat ≤ MAX_OI.toNat ∧ l.entryK.toNat - kSideOf m l.side ≤ B

def TypedKRate (w : TypedWorld) (lag δ : Nat) : AccountDb → Prop :=
  AllLegs w fun m l => l.rawBasis.toNat ≤ MAX_OI.toNat ∧ l.entryK.toNat ≤ K_MAX.toNat ∧
    ∃ steps : List (Bool × UInt64), steps.length ≤ lag ∧ (∀ s ∈ steps, s.2.toNat ≤ δ) ∧
      kSideOf m l.side = (kSeq l.entryK steps).toNat

theorem noSatLoss_arith {rawB diff : Nat} (hRaw : rawB ≤ MAX_OI.toNat)
    (hDiff : diff ≤ MAX_PRICE.toNat * K_SCALE.toNat) : rawB * diff ≤ (UInt64.size - 1) * chainPnlDenom := by
  have hO : MAX_OI.toNat = 10 ^ 13 := by decide
  have hP : MAX_PRICE.toNat = 10 ^ 12 := by decide
  have hK : K_SCALE.toNat = 10 ^ 4 := by decide
  have hD : chainPnlDenom = 10 ^ 10 := by decide
  have h19 : (10 ^ 19 : Nat) ≤ UInt64.size - 1 := by decide
  calc rawB * diff ≤ MAX_OI.toNat * (MAX_PRICE.toNat * K_SCALE.toNat) := Nat.mul_le_mul hRaw hDiff
    _ = 10 ^ 19 * chainPnlDenom := by rw [hO, hP, hK, hD]
    _ ≤ (UInt64.size - 1) * chainPnlDenom := Nat.mul_le_mul_right chainPnlDenom h19

theorem typedKDrift_noSatLoss {w : TypedWorld} {B : Nat} {c : AccountDb}
    (hB : B ≤ MAX_PRICE.toNat * K_SCALE.toNat) (h : TypedKDrift w B c) : TypedNoSatLoss w c :=
  fun k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw _ =>
    let ⟨hR, hD⟩ := h k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw
    noSatLoss_arith hR (Nat.le_trans hD hB)

theorem keeper_rate_noSatLoss {entryK : UInt64} {steps : List (Bool × UInt64)} {δ lag rawB : Nat}
    (hE : entryK.toNat ≤ K_MAX.toNat) (hδ : ∀ s ∈ steps, s.2.toNat ≤ δ)
    (hLen : steps.length ≤ lag) (hRate : lag * δ ≤ MAX_PRICE.toNat * K_SCALE.toNat) (hRaw : rawB ≤ MAX_OI.toNat) :
    rawB * (entryK.toNat - (kSeq entryK steps).toNat) ≤ (UInt64.size - 1) * chainPnlDenom := by
  have := kSeq_drift δ steps entryK hE hδ; have := Nat.mul_le_mul_right δ hLen; exact noSatLoss_arith hRaw (by omega)

theorem typedKRate_kDrift {w : TypedWorld} {lag δ : Nat} {c : AccountDb}
    (h : TypedKRate w lag δ c) : TypedKDrift w (lag * δ) c :=
  fun k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw =>
    let ⟨hR, hE, steps, hLen, hStep, hK⟩ := h k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw
    let _ := kSeq_drift δ steps _ hE hStep; have := Nat.mul_le_mul_right δ hLen; ⟨hR, by rw [hK]; omega⟩

def HandlerKRate (w : TypedWorld) (lag δ : Nat) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    TypedKRate w lag δ c →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    TypedKRate w lag δ (commitTx c metas signers sPost)

theorem allLegs_of_accts_eq {w : TypedWorld} {Q : Market → Leg → Prop} {c c' : AccountDb}
    (hAccts : c'.accts = c.accts) (h : AllLegs w Q c) : AllLegs w Q c' := by
  unfold AllLegs at h ⊢; rw [hAccts]; exact h

theorem allLegs_of_external {w : TypedWorld} {Q : Market → Leg → Prop} {ext : Pubkey} {c c' : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (h : AllLegs w Q c) : AllLegs w Q c' := by
  have hmk : MAGIC_MARKET ≠ 0 := by decide
  have hpf : MAGIC_PORTFOLIO ≠ 0 := by decide
  intro k m hm hl hd hst pk p j hp hpl hpd hj hact hmk' hside hraw
  obtain ⟨m1, _, h1m, _, rfl⟩ := ext_backtrack hNe hExt hm hl.1 (fun h' => hmk (hl.2.2.symm.trans h'))
  obtain ⟨p1, _, h1p, _, rfl⟩ := ext_backtrack hNe hExt hp hpl.1 (fun h' => hpf (hpl.2.2.symm.trans h'))
  exact h k m1 h1m hl hd hst pk p1 j h1p hpl hpd hj hact hmk' hside hraw

theorem typedChainTrace_noSatLoss_discharge {w : TypedWorld} (H : WaveHandlers w) {lag δ : Nat}
    (hKeep : ∀ o, HandlerKRate w lag δ o) (hRate : lag * δ ≤ MAX_PRICE.toNat * K_SCALE.toNat)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN)
    (h0 : w.Inv c0) (hK0 : TypedKRate w lag δ c0) :
    TypedKRate w lag δ cN ∧ TypedNoSatLoss w cN := by
  suffices hS : ∀ {log : List StepRec} {c0 cN : AccountDb}, TypedChainTrace w log c0 cN →
      w.Inv c0 → TypedKRate w lag δ c0 → TypedKRate w lag δ cN from
    ⟨hS tr h0 hK0, typedKDrift_noSatLoss hRate (typedKRate_kDrift (hS tr h0 hK0))⟩
  intro log c0 cN tr; induction tr with
  | refl => intro _ hk; exact hk
  | step tr' h ih =>
    intro hI hk; have hK1 := ih hI hk; have hI1 := (typedChainTrace_facts H tr' hI).1
    cases h with
    | tick hAccts => exact allLegs_of_accts_eq hAccts hK1
    | external ext hNe hExt => exact allLegs_of_external hNe hExt hK1
    | failed => exact hK1
    | live o c metas signers ix hCpi sPost hB' hPol hSign hRun _ =>
      exact hKeep o _ metas signers ix hCpi sPost hB' hI1 hPol hSign hK1 hRun

end Percolator.Verify.TypedChainComposition
