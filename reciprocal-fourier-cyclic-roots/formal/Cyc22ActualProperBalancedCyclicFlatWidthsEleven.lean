module

public import Cyc22ActualCyclicFlatExclusionWidthAtMostNine
public import Cyc22ActualCyclicFlatExclusionWidthTen
public import Mathlib.Data.Finset.Sum

public section

/-! Actual proper balanced cyclic C22 flats can only occur at literal widths 11+11. The
independent exclusions through nine and at ten supply the lower bound. The complement is taken
in all original tagged forms, so its left and right carriers are the literal complements in
their respective Fin 22 universes, not in a CRT parity subset. The same actual complement
invariance supplies the complementary lower bound. No central rank equality, midpoint family
description or completeness, signed rank sum, or numerical length is inferred. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Actual_no_properBalancedCyclicFlat_of_left_width_le_ten
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hWidth : E.toLeft.card ≤ 10) :
    ¬ C22ActualProperBalancedCyclicFlat q E := by
  by_cases hNine : E.toLeft.card ≤ 9
  · exact c22Actual_no_properBalancedCyclicFlat_of_left_width_le_nine q E hNine
  · exact c22Actual_no_properBalancedCyclicFlat_of_left_width_eq_ten q E (by omega)

/-- In the full tagged label set, complement subtracts each literal
shore's size from 22. This does not complement a single parity slice. -/
theorem c22Actual_literal_shore_cards_compl (E : Finset FourierTag22) :
    (Eᶜ).toLeft.card = 22 - E.toLeft.card ∧
      (Eᶜ).toRight.card = 22 - E.toRight.card := by
  classical
  have hLeft : (Eᶜ).toLeft = E.toLeftᶜ := by
    ext a
    simp only [Finset.mem_toLeft,Finset.mem_compl]
  have hRight : (Eᶜ).toRight = E.toRightᶜ := by
    ext j
    simp only [Finset.mem_toRight,Finset.mem_compl]
  constructor
  · rw [hLeft,Finset.card_compl,Fintype.card_fin]
  · rw [hRight,Finset.card_compl,Fintype.card_fin]

theorem c22Actual_properBalancedCyclicFlat_widths_eq_eleven
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E) :
    E.toLeft.card = 11 ∧ E.toRight.card = 11 := by
  have lower (S : Finset FourierTag22) (hS : C22ActualProperBalancedCyclicFlat q S) :
      11 ≤ S.toLeft.card := by
    by_contra h
    exact c22Actual_no_properBalancedCyclicFlat_of_left_width_le_ten q S (by omega) hS
  have hLo := lower E hCyc
  have hCompLo := lower Eᶜ hCyc.compl
  rw [(c22Actual_literal_shore_cards_compl E).1] at hCompLo
  have hLeft : E.toLeft.card = 11 := by omega
  have hBalance := (c22Actual_balance_iff_equal_shore_cards q E).mp hCyc.balanced
  exact ⟨hLeft,hBalance.symm.trans hLeft⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
