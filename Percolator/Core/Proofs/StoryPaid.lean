import Percolator.Core.Proofs.StoryBegin

/-!
# One history of Core: the deposits, the cross-margin buffer and the bankruptcy buffer
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.PayIn

theorem paid_portfolio {n : UInt64} {o b : Body} (will : IsBody b Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (record : { Rec.Portfolio.readBytes o.data with
      capital := (Rec.Portfolio.readBytes o.data).capital + n, bankrupt := 0 } =
      Rec.Portfolio.readBytes b.data)
    (places : ∀ j < 8, positionIn o.data j = positionIn b.data j) (x : ChainAcct)
    (got : Goal.portfolio.Got o.data x.data n) (takes : Goal.portfolio.Takes x program dex)
    (same : Goal.portfolio = .portfolio → ∀ j < 8, positionIn x.data j = positionIn o.data j) : x.data = b.data :=
  portfolio_is takes.1 will (got.trans record) fun j low => (same rfl j low).trans (places j low)

/-- `n` more in the cross-margin buffer. -/
def moreCrossMarginBuffer (n : UInt64) (m : Rec.Market) : Rec.Market := { m with crossMarginBuffer :=
    m.crossMarginBuffer + n }
/-- `n` more in the bankruptcy buffer. -/
def moreBankruptcyBuffer (n : UInt64) (m : Rec.Market) : Rec.Market := { m with bankruptcyBuffer :=
    m.bankruptcyBuffer + n }

theorem paid_crossMarginBuffer {n : UInt64} {o b : Body} (will : IsBody b Rec.Market.size Rec.Market.marker)
    (record : moreCrossMarginBuffer n (Rec.Market.readBytes o.data) = Rec.Market.readBytes b.data) (x : ChainAcct)
    (got : Goal.crossMarginBuffer.Got o.data x.data n) (takes : Goal.crossMarginBuffer.Takes x program dex)
    (_ : Goal.crossMarginBuffer = .portfolio → ∀ j < 8, positionIn x.data j = positionIn o.data j) : x.data = b.data :=
  market_is takes.1 will (got.trans record)

theorem paid_bankruptcyBuffer {n : UInt64} {o b : Body} (will : IsBody b Rec.Market.size Rec.Market.marker)
    (record : moreBankruptcyBuffer n (Rec.Market.readBytes o.data) = Rec.Market.readBytes b.data) (x : ChainAcct)
    (got : Goal.bankruptcyBuffer.Got o.data x.data n) (takes : Goal.bankruptcyBuffer.Takes x program dex)
    (_ : Goal.bankruptcyBuffer = .portfolio → ∀ j < 8, positionIn x.data j = positionIn o.data j) : x.data = b.data :=
  market_is takes.1 will (got.trans record)

/-- The payment is allowed. -/
macro "may_pay" : tactic => `(tactic| (
  refine ⟨rfl, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decided
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | exact ⟨by decide +kernel, by decide +kernel, .inl (by decide +kernel)⟩))

/-- The payer has the tokens. -/
macro "has_tokens" : tactic => `(tactic| (
  constructor
  all_goals decide +kernel))

theorem to_annPaid : Leads withCleo (payMetas ann annKey annTokens) [annKey] (amountData Goal.portfolio.op 1000000000)
    annPaid := by
  have p := put_ann withCleo annPaid.ann annPaid.vault 4000000000
  refine pay_step small_withCleo .portfolio ann annKey annTokens 1000000000 (by decide +kernel) withCleo.ann
    annPaid.ann 5000000000 4000000000 0 1000000000 (of_in (w := withCleo) .one)
    annTokens_in vault_in (by may_pay) (by has_tokens) ⟨rfl, rfl, by decide⟩
    (paid_portfolio ⟨by decide +kernel, by decide +kernel⟩ (by looked_up) (by looked_up))
    (by decide) rfl (by decide +kernel) (by decide +kernel) p.1 p.2

theorem small_annPaid : Small annPaid := small_of (by decide +kernel)

theorem to_bobPaid : Leads annPaid (payMetas bob bobKey bobTokens) [bobKey] (amountData Goal.portfolio.op 610000000)
    bobPaid := by
  have p := put_bob annPaid bobPaid.bob bobPaid.vault 4390000000
  refine pay_step small_annPaid .portfolio bob bobKey bobTokens 610000000 (by decide +kernel) annPaid.bob
    bobPaid.bob 5000000000 4390000000 1000000000 1610000000 (of_in (w := annPaid) .two)
    bobTokens_in vault_in (by may_pay) (by has_tokens) ⟨rfl, rfl, by decide⟩
    (paid_portfolio ⟨by decide +kernel, by decide +kernel⟩ (by looked_up) (by looked_up))
    (by decide) rfl (by decide +kernel) (by decide +kernel) p.1 p.2

theorem small_bobPaid : Small bobPaid := small_of (by decide +kernel)

theorem to_cleoPaid : Leads bobPaid (payMetas cleo cleoKey cleoTokens) [cleoKey]
    (amountData Goal.portfolio.op 2000000000)
    cleoPaid := by
  have p := put_cleo bobPaid cleoPaid.cleo cleoPaid.vault 3000000000
  refine pay_step small_bobPaid .portfolio cleo cleoKey cleoTokens 2000000000 (by decide +kernel) bobPaid.cleo
    cleoPaid.cleo 5000000000 3000000000 1610000000 3610000000 (of_in (w := bobPaid) .three)
    cleoTokens_in vault_in (by may_pay) (by has_tokens) ⟨rfl, rfl, by decide⟩
    (paid_portfolio ⟨by decide +kernel, by decide +kernel⟩ (by looked_up) (by looked_up))
    (by decide) rfl (by decide +kernel) (by decide +kernel) p.1 p.2

theorem small_cleoPaid : Small cleoPaid := small_of (by decide +kernel)

theorem small_crossMarginBufferShared : Small crossMarginBufferShared := small_of (by decide +kernel)

theorem crossMarginBacked_record : moreCrossMarginBuffer 1600000000 (Rec.Market.readBytes
    crossMarginBufferShared.market.data) =
    Rec.Market.readBytes crossMarginBacked.market.data := by market_record

theorem crossMarginBacked_allowed : (payCall small_crossMarginBufferShared .crossMarginBuffer market saver poolTokens
    1600000000
    (by decide +kernel)).Allowed := by may_pay

theorem to_crossMarginBacked : Leads crossMarginBufferShared (payMetas market saver poolTokens) [saver]
    (amountData Goal.crossMarginBuffer.op 1600000000)
    crossMarginBacked := by
  have p := put_market crossMarginBufferShared crossMarginBacked.market crossMarginBacked.vault 3400000000
  refine pay_step small_crossMarginBufferShared .crossMarginBuffer market saver poolTokens 1600000000
      (by decide +kernel)
    crossMarginBufferShared.market
    crossMarginBacked.market 5000000000 3400000000 3610000000 5210000000 market_in
    poolTokens_in vault_in crossMarginBacked_allowed (by has_tokens) ⟨rfl, rfl, by decide⟩
    (paid_crossMarginBuffer ⟨by decide +kernel, by decide +kernel⟩ crossMarginBacked_record)
    (by decide) rfl (by decide +kernel) (by decide +kernel) p.1 p.2

theorem small_crossMarginBacked : Small crossMarginBacked := small_of (by decide +kernel)

theorem small_bankruptcyBufferShared : Small bankruptcyBufferShared := small_of (by decide +kernel)

theorem bankruptcyBacked_record : moreBankruptcyBuffer 100000000 (Rec.Market.readBytes
    bankruptcyBufferShared.market.data) =
    Rec.Market.readBytes bankruptcyBacked.market.data := by market_record

theorem bankruptcyBacked_allowed : (payCall small_bankruptcyBufferShared .bankruptcyBuffer market saver poolTokens
    100000000
    (by decide +kernel)).Allowed := by may_pay

theorem to_bankruptcyBacked : Leads bankruptcyBufferShared (payMetas market saver poolTokens) [saver]
    (amountData Goal.bankruptcyBuffer.op 100000000)
    bankruptcyBacked := by
  have p := put_market bankruptcyBufferShared bankruptcyBacked.market bankruptcyBacked.vault 3300000000
  refine pay_step small_bankruptcyBufferShared .bankruptcyBuffer market saver poolTokens 100000000 (by decide +kernel)
      bankruptcyBufferShared.market
    bankruptcyBacked.market 3400000000 3300000000 5210000000 5310000000 market_in
    poolTokens_in vault_in bankruptcyBacked_allowed (by has_tokens) ⟨rfl, rfl, by decide⟩
    (paid_bankruptcyBuffer ⟨by decide +kernel, by decide +kernel⟩ bankruptcyBacked_record)
    (by decide) rfl (by decide +kernel) (by decide +kernel) p.1 p.2

theorem small_bankruptcyBacked : Small bankruptcyBacked := small_of (by decide +kernel)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
