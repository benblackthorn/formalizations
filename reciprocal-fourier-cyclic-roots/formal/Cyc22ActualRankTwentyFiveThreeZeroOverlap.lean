module

public import Cyc22ActualRankTwentySwappedOverlapAtMostOne
public import Cyc22ActualRankTwentyThreeFiveZeroOverlap

public section

/-! The alternate original minority widths (5,3) reduce to the proved (3,5) branch on the
literal same-q tag swap. Its coordinate intersection is exactly the original Fourier residue
intersection, not the original coordinate residue intersection. The forward theorem constructs
its own local charts at the swapped mask. Zero relevant intersection only; no overlap-one
result, unconditional rank-twenty exclusion, tally, data, or build. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Same physical q and both original Fourier parity slices;
after the tag swap they are the forward theorem's coordinate slices. -/
theorem c22Actual_rankTwenty_fiveThree_wzero_false
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hr : c22RankTwentyFourierMinoritySize E = 5)
    (he : c22RankTwentyCoordinateMinoritySize E = 3)
    (hw : (c22RankTwentySelectedFourierResidues E 0 ∩
      c22RankTwentySelectedFourierResidues E 1).card = 0) : False := by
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
  have hr' : c22RankTwentyFourierMinoritySize E' = 3 := by
    simpa only [E', c22RankTwenty_fourierMinoritySize_swap] using he
  have he' : c22RankTwentyCoordinateMinoritySize E' = 5 := by
    simpa only [E', c22RankTwenty_coordinateMinoritySize_swap] using hr
  have hw' : (c22RankTwentySelectedCoordinateResidues E' 0 ∩
      c22RankTwentySelectedCoordinateResidues E' 1).card = 0 :=
    (congrArg Finset.card
      (c22RankTwenty_swapped_coordinate_shared_and_absent_eq_original_fourier E).1).trans hw
  exact c22Actual_rankTwenty_threeFive_wzero_false q E' hCyc' hLeft' hRight' hRank' hr' he' hw'

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
