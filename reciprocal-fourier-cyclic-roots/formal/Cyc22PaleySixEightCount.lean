module

public import Cyc22PaleySixEight
public import Cyc22PaleyEightTally
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem six_eight_empty (q : C22ProjectiveRoot) : positiveSites q 6 8 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨U,V⟩ hp
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  have hr := six_eight_rank q (U := U) (V := V) hu hv hf
  rw [loss_sites,hu] at hl
  change 0 < (6 : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hl
  omega

/-- Chart counts outside the four specified exceptional sizes. -/
abbrev SevenCounts (q : C22ProjectiveRoot) : Prop :=
  ∀ m n : ℕ, RemainingShape m n → (m,n) ≠ (7,10) → (m,n) ≠ (7,9) →
    (m,n) ≠ (8,10) → (m,n) ≠ (6,8) → (positiveSites q m n).card = chartCount m n

theorem eight_of_seven {q : C22ProjectiveRoot} (h : SevenCounts q) : EightCounts q := by
  intro m n hs hx hy hz
  by_cases e : (m,n) = (6,8)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [six_eight_empty,Finset.card_empty]; rfl
  · exact h m n hs hx hy hz e

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
