module

public import Cyc22ActualRankTwentyCoordinateSmallerGap
public import Cyc22ActualRankTwentyCoordinateTwoSiteExclusion

public section

/-! Actual rank-twenty width-eleven L17 in both original directions. The coordinate-smaller
lemma is applied on the original E or on its literal same-q tag swap, with a fresh input chart
and output chart of that selected set. No chart is reused across the swap. Only the two ordered
minimum-size patterns (3,5) and (5,3) are asserted. No overlap condition, final rank exclusion,
or tally. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem c22RankTwenty_selectedCoordinateResidues_swap (E : Finset FourierTag22) (s : Fin 2) :
    c22RankTwentySelectedCoordinateResidues (swapSelected22 E) s =
      c22RankTwentySelectedFourierResidues E s := by
  ext r
  simp only [c22RankTwentySelectedFourierResidues, c22RankTwentySelectedCoordinateResidues,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_swapSelected22]; rfl

theorem c22RankTwenty_fourierMinoritySize_swap (E : Finset FourierTag22) :
    c22RankTwentyFourierMinoritySize (swapSelected22 E) =
      c22RankTwentyCoordinateMinoritySize E := by
  simp only [c22RankTwentyFourierMinoritySize, c22RankTwentyCoordinateMinoritySize,
    c22RankTwenty_selectedFourierResidues_swap]

theorem c22RankTwenty_coordinateMinoritySize_swap (E : Finset FourierTag22) :
    c22RankTwentyCoordinateMinoritySize (swapSelected22 E) =
      c22RankTwentyFourierMinoritySize E := by
  simp only [c22RankTwentyFourierMinoritySize, c22RankTwentyCoordinateMinoritySize,
    c22RankTwenty_selectedCoordinateResidues_swap]

/-- Produce both local charts on this exact selected set before using
the coordinate-smaller bound. -/
theorem c22Actual_rankTwenty_coordinate_smaller_gap_two
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hOrder : c22RankTwentyCoordinateMinoritySize E < c22RankTwentyFourierMinoritySize E) :
    c22RankTwentyCoordinateMinoritySize E + 2 ≤ c22RankTwentyFourierMinoritySize E := by
  obtain ⟨P⟩ := c22Actual_rankTwenty_localInputTwoPlane q E hLeft hRight hRank
  obtain ⟨C⟩ := P.exists_localOutputTwoPlane hLeft hRight hRank
  exact c22Actual_rankTwenty_coordinate_smaller_gap_two_of_outputChart
    q E hCyc hLeft hRight hRank P C hOrder

/-- The size conclusion is on the original physical Fourier and
coordinate masks, in that order. -/
theorem c22Actual_rankTwenty_minority_sizes_three_five_or_five_three
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    (c22RankTwentyFourierMinoritySize E = 3 ∧ c22RankTwentyCoordinateMinoritySize E = 5) ∨
      (c22RankTwentyFourierMinoritySize E = 5 ∧ c22RankTwentyCoordinateMinoritySize E = 3) := by
  have hWindow :=
    c22Actual_rankTwenty_minority_sizes_between_three_and_five q E hCyc hLeft hRight hRank
  change (3 ≤ c22RankTwentyFourierMinoritySize E ∧ c22RankTwentyFourierMinoritySize E ≤ 5) ∧
    (3 ≤ c22RankTwentyCoordinateMinoritySize E ∧
        c22RankTwentyCoordinateMinoritySize E ≤ 5) at hWindow
  obtain ⟨⟨hFlo,hFhi⟩,⟨hClo,hChi⟩⟩ := hWindow
  obtain ⟨_,_,_,_,_,_,_,_,hOrient⟩ :=
    c22Actual_rankTwenty_widthEleven_exists_orientation q E hCyc hLeft hRight hRank
  unfold C22RankTwentyWidthElevenOrientation at hOrient
  rcases hOrient with ⟨hOrder,_,_⟩ | ⟨hOrder,_,_⟩
  · let E' := swapSelected22 E
    have hCyc' : C22ActualProperBalancedCyclicFlat q E' :=
      c22_actualCyclicFlat_swapSelected q E hCyc
    have hCount := (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft
    have hRight' : E'.toRight.card = 11 :=
      (c22RankTwenty_selectedFourierResidueCards_add E').symm.trans
        (by simpa only [E', c22RankTwenty_selectedFourierResidues_swap] using hCount)
    have hLeft' : E'.toLeft.card = 11 :=
      ((c22Actual_balance_iff_equal_shore_cards q E').mp hCyc'.balanced).trans hRight'
    have hRank' : (c22PhysicalProjectiveDecone q).centralRank E' = 20 :=
      (c22Actual_centralRank_swapSelected22 q E).trans hRank
    have hOrder' : c22RankTwentyCoordinateMinoritySize E' <
        c22RankTwentyFourierMinoritySize E' := by
      simpa only [E', c22RankTwenty_coordinateMinoritySize_swap,
        c22RankTwenty_fourierMinoritySize_swap] using hOrder
    have hGap : c22RankTwentyFourierMinoritySize E + 2 ≤ c22RankTwentyCoordinateMinoritySize E := by
      simpa only [E', c22RankTwenty_coordinateMinoritySize_swap,
        c22RankTwenty_fourierMinoritySize_swap] using
        c22Actual_rankTwenty_coordinate_smaller_gap_two q E' hCyc' hLeft' hRight' hRank' hOrder'
    exact Or.inl ⟨by omega, by omega⟩
  · have hGap := c22Actual_rankTwenty_coordinate_smaller_gap_two q E hCyc hLeft hRight hRank hOrder
    exact Or.inr ⟨by omega, by omega⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
