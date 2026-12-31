import Percolator.Core.Proofs.StoryCrash
import Percolator.Core.Proofs.StoryPath

/-!
# The crash: eight more prices, one after the other

Each is 6% higher than the one before, the most that one update may move (the last one less), and comes two slots later.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-- A way of the program that `d` deploys. -/
def Goes (d : Deployment) (w w' : World) : Prop := ∃ es, HistoryPath (EntryStep d) (chain w) es (chain w')

theorem Goes.then {d : Deployment} {a b c : World} {e : TxEntry} (rest : Goes d a b)
    (step : EntryStep d (chain b) e (chain c)) : Goes d a c :=
  let ⟨_, path⟩ := rest
  ⟨_, path_append path (.entry step (.nil _))⟩

theorem Goes.wait {d : Deployment} {a b c : World} (rest : Goes d a b) (slot : b.slot.toNat ≤ c.slot.toNat)
    (same : allAccounts c = allAccounts b) : Goes d a c := by
  obtain ⟨_, path⟩ := rest
  have accts : (chain c).accts = (chain b).accts := by
    unfold chain WitnessAuto.mkChain
    rw [same]
  exact ⟨_, path_append path (.time (c' := chain c) slot accts (.nil _))⟩

theorem small_climbed (now : UInt64) (slot price : Nat) : Small (climbed now slot price) := by
  have rest : Small traded := small_of (by decide +kernel)
  intro a member
  have others_ : a ∈ allAccounts traded ∨ a = (pricedAt slot price).at_ market := by
    have all (w : World) (now : UInt64) (b : Body) : ∀ a ∈ allAccounts { w with slot := now, market := b },
        a ∈ allAccounts w ∨ a ∈ [b.at_ market] := by others
    simpa using all traded now _ a member
  rcases others_ with old | rfl
  · exact rest a old
  · have long (l : List (Nat × Nat)) : (words Rec.Market.size.toNat l).size = Rec.Market.size.toNat := by
      simp [words, ByteArray.size]
    exact Nat.le_trans (Nat.le_of_eq (long _)) (by decide)

open Percolator.Core.Audit.Cranks in
/-- One price, from its numbers. -/
theorem climb (now : UInt64) (slot price next : Nat) (new long short : UInt64)
    (will : IsBody (pricedAt now.toNat next) Rec.Market.size Rec.Market.marker)
    (lim : Positions.Limits (priceCall (small_climbed now slot price) .one new).mkt.before)
    (allowed : (priceCall (small_climbed now slot price) .one new).Allowed)
    (owed : UInt64.ofNat (PREM_ZERO.toNat + (priceCall (small_climbed now slot price) .one new).left).toNat =
      4611686018427387904)
    (up : UInt64.ofNat (priceCall (small_climbed now slot price) .one new).kLong.toNat = long)
    (down : UInt64.ofNat (priceCall (small_climbed now slot price) .one new).kShort.toNat = short)
    (is : (priceCall (small_climbed now slot price) .one new).new = new)
    (leftUp : UInt64.ofNat (priceCall (small_climbed now slot price) .one new).remLong.toNat = 0)
    (leftDown : UInt64.ofNat (priceCall (small_climbed now slot price) .one new).remShort.toNat = 0)
    (record : repriced now new 4611686018427387904 long short (Rec.Market.readBytes (pricedAt slot price).data) =
      Rec.Market.readBytes (pricedAt now.toNat next).data) :
    Leads (climbed now slot price) (priceMetas .one) [priceKey] (priceData new) (climbed now now.toNat next) :=
  price_step (small_climbed now slot price) .one (pricedAt now.toNat next) will
    ⟨rfl, rfl, show (10000000 : UInt64) ≠ 0 by decide⟩ new lim allowed
    (price_numbers _ _ _ owed up down is leftUp leftDown record)

macro "climb_facts" : tactic => `(tactic| (
  price_words [climbed, pricedAt]
  decide +kernel))

macro "climbs" : tactic => `(tactic| (
  refine climb _ _ _ _ _ _ _ ⟨by decide +kernel, by decide +kernel⟩ ?_ ?_ (by climb_facts) rfl rfl
    (by decide +kernel) (by climb_facts) (by climb_facts) ?_
  · climb_facts
  · refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | climb_facts
      | decided
  · unfold repriced
    price_words [climbed, pricedAt]
    exact of_numbers (by decide +kernel)))

theorem to_second : Leads (climbed 1012 1010 1080000) (priceMetas .one) [priceKey] (priceData 1144800)
    (climbed 1012 (UInt64.toNat 1012) 1144800) := by climbs

theorem to_third : Leads (climbed 1014 1012 1144800) (priceMetas .one) [priceKey] (priceData 1213488)
    (climbed 1014 (UInt64.toNat 1014) 1213488) := by climbs

theorem to_fourth : Leads (climbed 1016 1014 1213488) (priceMetas .one) [priceKey] (priceData 1286297)
    (climbed 1016 (UInt64.toNat 1016) 1286297) := by climbs

theorem to_fifth : Leads (climbed 1018 1016 1286297) (priceMetas .one) [priceKey] (priceData 1363474)
    (climbed 1018 (UInt64.toNat 1018) 1363474) := by climbs

theorem to_sixth : Leads (climbed 1020 1018 1363474) (priceMetas .one) [priceKey] (priceData 1445282)
    (climbed 1020 (UInt64.toNat 1020) 1445282) := by climbs

theorem to_seventh : Leads (climbed 1022 1020 1445282) (priceMetas .one) [priceKey] (priceData 1531998)
    (climbed 1022 (UInt64.toNat 1022) 1531998) := by climbs

theorem to_eighth : Leads (climbed 1024 1022 1531998) (priceMetas .one) [priceKey] (priceData 1623917)
    (climbed 1024 (UInt64.toNat 1024) 1623917) := by climbs

theorem to_top : Leads (climbed 1026 1024 1623917) (priceMetas .one) [priceKey] (priceData 1713822)
    (climbed 1026 (UInt64.toNat 1026) 1713822) := by climbs

theorem first_is : moved = climbed 1010 1010 1080000 := rfl

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
