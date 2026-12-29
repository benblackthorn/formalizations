module

public import Cyc22ActualCyclicFlatFullSupportRelation
public import Cyc22ActualNoMixedTwoFullTenSupports
public import Mathlib.Data.Finset.Sum

public section

/-! The literal width-ten proper balanced cyclic-flat exclusion. The no-coloop kernel witness
uses every original selected label, so both support equalities are exact, not bounds. The
existing pure-parity exclusions make each of its four physical channels live (the ≤11 guard is
immediate); the same-root cap-ten contradiction now applies. No width-at-most-nine conclusion,
rank-20 exclusion, midpoint circuit statement, or census is used. This does not exclude
arbitrary dependent flats, cyclic nonflats, or 10+10 dependencies. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Both literal shores of a proper balanced cyclic flat cannot have
width ten. No rank or supplied full-support relation is a premise. -/
theorem c22Actual_no_properBalancedCyclicFlat_of_both_widths_eq_ten
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hLeft : E.toLeft.card = 10) (hRight : E.toRight.card = 10) :
    ¬ C22ActualProperBalancedCyclicFlat q E := by
  classical
  intro hCyc
  obtain ⟨d,hd,hRel,hExact⟩ :=
      c22Actual_exists_fullSupportRelation_of_properBalancedCyclicFlat q E hCyc
  have hCoordinate : c22ActualCoordinateCoeffSupport d = E.toLeft := by
    ext i
    simp only [c22ActualCoordinateCoeffSupport,Finset.mem_filter,Finset.mem_univ,true_and,
      hExact,Finset.mem_toLeft]
  have hFourier : c22ActualFourierCoeffSupport d = E.toRight := by
    ext j
    simp only [c22ActualFourierCoeffSupport,Finset.mem_filter,Finset.mem_univ,true_and,
      hExact,Finset.mem_toRight]
  have hLeft11 : E.toLeft.card ≤ 11 := hLeft.le.trans (by decide)
  have hRight11 : E.toRight.card ≤ 11 := hRight.le.trans (by decide)
  have hLive := c22Actual_nonzeroRelation_live_each_shore_parity_of_width_le_eleven
    q E hCyc hLeft11 hRight11 d hd hRel (fun i hi => (hExact i).mp hi)
  have hBoth (s : Fin 2) :
      (∃ i : Fin 22, i.val % 2 = s.val ∧ d (Sum.inl i) ≠ 0) ∧
      (∃ j : Fin 22, j.val % 2 = s.val ∧ d (Sum.inr j) ≠ 0) := by
    obtain ⟨⟨i,_,hi,hdi⟩,⟨j,_,hj,hdj⟩⟩ := hLive s
    exact ⟨⟨i,hi,hdi⟩,⟨j,hj,hdj⟩⟩
  exact c22Actual_no_mixedRelation_of_both_literal_supports_ten q d hRel
    (by rw [hCoordinate,hLeft]) (by rw [hFourier,hRight]) hBoth

theorem c22Actual_no_properBalancedCyclicFlat_of_left_width_eq_ten
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hLeft : E.toLeft.card = 10) :
    ¬ C22ActualProperBalancedCyclicFlat q E := by
  intro hCyc
  have hSame := (c22Actual_balance_iff_equal_shore_cards q E).mp hCyc.balanced
  exact c22Actual_no_properBalancedCyclicFlat_of_both_widths_eq_ten
    q E hLeft (hSame.symm.trans hLeft) hCyc

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
