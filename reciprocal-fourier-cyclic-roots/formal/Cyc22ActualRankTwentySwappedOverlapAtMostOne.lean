module

public import Cyc22ActualRankTwentyCoordinateOverlapAtMostOne

public section

/-! Same-q opposite orientation of the actual C22 rank-twenty overlap bound. The two output key
masks after tag exchange are the original two Fourier key masks, in the same physical parity
order and at the same literal base sites. Both the intersection and the omitted union commute
with this exchange. No overlap-case proof, circuit census or family enumeration. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem c22RankTwenty_swapped_coordinate_shared_and_absent_eq_original_fourier
    (E : Finset FourierTag22) :
    (c22RankTwentySelectedCoordinateResidues (swapSelected22 E) 0 ∩
      c22RankTwentySelectedCoordinateResidues (swapSelected22 E) 1) =
      (c22RankTwentySelectedFourierResidues E 0 ∩ c22RankTwentySelectedFourierResidues E 1) ∧
    ((c22RankTwentySelectedCoordinateResidues (swapSelected22 E) 0 ∪
      c22RankTwentySelectedCoordinateResidues (swapSelected22 E) 1)ᶜ) =
      ((c22RankTwentySelectedFourierResidues E 0 ∪ c22RankTwentySelectedFourierResidues E 1)ᶜ) := by
  constructor <;> rw [c22RankTwenty_selectedCoordinateResidues_swap E 0,
    c22RankTwenty_selectedCoordinateResidues_swap E 1]

/-- The original coordinate-small direction is the literal Fourier-small
direction after the physical tag exchange; the resulting output overlap
is the intersection of the original Fourier masks. -/
theorem c22Actual_rankTwenty_fourier_overlap_le_one_of_coordinate_minority_three
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hThree : c22RankTwentyCoordinateMinoritySize E = 3) :
    (c22RankTwentySelectedFourierResidues E 0 ∩
      c22RankTwentySelectedFourierResidues E 1).card ≤ 1 := by
  let E' := swapSelected22 E
  have hCyc' : C22ActualProperBalancedCyclicFlat q E' :=
    c22_actualCyclicFlat_swapSelected q E hCyc
  have hLeft' : E'.toLeft.card = 11 :=
    (c22RankTwenty_selectedCoordinateResidueCards_add E').symm.trans
      (by simpa only [E', c22RankTwenty_selectedCoordinateResidues_swap] using
        (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight)
  have hRight' : E'.toRight.card = 11 :=
    (c22RankTwenty_selectedFourierResidueCards_add E').symm.trans
      (by simpa only [E', c22RankTwenty_selectedFourierResidues_swap] using
        (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft)
  have hRank' : (c22PhysicalProjectiveDecone q).centralRank E' = 20 :=
    (c22Actual_centralRank_swapSelected22 q E).trans hRank
  have hThree' : c22RankTwentyFourierMinoritySize E' = 3 := by
    simpa only [E', c22RankTwenty_fourierMinoritySize_swap] using hThree
  have h := c22Actual_rankTwenty_coordinate_overlap_le_one_of_fourier_minority_three
    q E' hCyc' hLeft' hRight' hRank' hThree'
  simpa only [E', c22RankTwenty_selectedCoordinateResidues_swap] using h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
