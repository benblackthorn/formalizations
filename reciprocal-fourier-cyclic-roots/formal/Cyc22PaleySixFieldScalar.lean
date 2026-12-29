module

public import Cyc22PaleySixFieldTables
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem cubic_only {W : Keys} {t v c : F} (ht : t = 2 ∨ t = 3)
    (hc : c ≠ 0) (hw : 3 ≤ W.card) (he : ∀ x ∈ W, v*cubic t x = c) :
    t = 3 ∧ W = Y 0 9 := by
  have hv : v ≠ 0 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    intro h
    exact hc ((he x hx).symm.trans (by rw [h,zero_mul]))
  have hk := div_ne_zero hc hv
  have hs : W ⊆ cubicRow t (c/v) := by
    intro x hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(eq_div_iff hv).mpr ((mul_comm _ _).trans (he _ hx))⟩
  have hl := hw.trans (Finset.card_le_card hs)
  rcases ht with rfl|rfl
  · exact False.elim ((not_lt_of_ge hl) (scalar_cubic_two _ hk))
  · rw [(scalar_cubic_three _ hk hl).2] at hs
    exact ⟨rfl,Finset.eq_of_subset_of_card_le hs (by rw [scalar_targets.2.2.2]; exact hw)⟩

theorem quartic_only {W : Keys} {t u v c : F} (ht : t = 2 ∨ t = 3)
    (hc : c ≠ 0) (hw : W.card = 4) (he : ∀ x ∈ W, (u*x+v)*cubic t x = c) :
    t = 2 ∧ W = outer 1 1 := by
  have hu : u ≠ 0 := by
    intro h
    simp only [h,zero_mul,zero_add] at he
    have hh := (cubic_only (W := W) ht hc (by omega) he).2
    rw [hh,scalar_targets.2.2.2] at hw
    exact (by decide : (3:ℕ) ≠ 4) hw
  have hk := div_ne_zero hc hu
  have hs : W ⊆ quarticRow t (-v/u) (c/u) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(eq_div_iff hu).mpr ?_⟩
    rw [mul_right_comm,sub_mul,div_mul_cancel₀ _ hu,sub_neg_eq_add,mul_comm x u,he _ hx]
  have hl := Finset.card_le_card hs
  rw [hw] at hl
  rcases ht with rfl|rfl
  · rw [(scalar_quartic_two _ _ hk hl).2.2] at hs
    exact ⟨rfl,Finset.eq_of_subset_of_card_le hs (by rw [hw,scalar_targets.2.2.1])⟩
  · exact False.elim ((not_lt_of_ge hl) (scalar_quartic_three _ _ hk))

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
