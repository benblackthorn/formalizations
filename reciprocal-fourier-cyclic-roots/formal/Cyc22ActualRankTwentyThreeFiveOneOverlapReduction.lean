module

public import Cyc22ActualRankTwentyFiveThreeZeroOverlap

public section

/-! The remaining actual rank-twenty case after both zero-overlap exclusions. In original
orientation, the coordinate intersection is used at (3,5); the Fourier intersection is used at
(5,3). Each cap comes from a literal three-site input shore, directly or on the same-q tag swap.
After that swap if necessary, the remaining object is an actual (3,5) width-eleven proper
balanced cyclic flat of rank twenty, with coordinate residue intersection of cardinal one. No
proof of the overlap-one contradiction, rank-twenty exclusion, family count, or build. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Actual_rankTwenty_minority_sizes_and_relevant_overlap_one
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    (c22RankTwentyFourierMinoritySize E = 3 ∧
      c22RankTwentyCoordinateMinoritySize E = 5 ∧
      (c22RankTwentySelectedCoordinateResidues E 0 ∩
        c22RankTwentySelectedCoordinateResidues E 1).card = 1) ∨
    (c22RankTwentyFourierMinoritySize E = 5 ∧
      c22RankTwentyCoordinateMinoritySize E = 3 ∧
      (c22RankTwentySelectedFourierResidues E 0 ∩
        c22RankTwentySelectedFourierResidues E 1).card = 1) := by
  rcases c22Actual_rankTwenty_minority_sizes_three_five_or_five_three q E hCyc hLeft hRight hRank
    with ⟨hr,he⟩ | ⟨hr,he⟩
  · have hCap := c22Actual_rankTwenty_coordinate_overlap_le_one_of_fourier_minority_three
      q E hCyc hLeft hRight hRank hr
    have hNonzero : (c22RankTwentySelectedCoordinateResidues E 0 ∩
        c22RankTwentySelectedCoordinateResidues E 1).card ≠ 0 :=
      fun hw => c22Actual_rankTwenty_threeFive_wzero_false q E hCyc hLeft hRight hRank hr he hw
    exact Or.inl ⟨hr,he,by omega⟩
  · have hCap := c22Actual_rankTwenty_fourier_overlap_le_one_of_coordinate_minority_three
      q E hCyc hLeft hRight hRank he
    have hNonzero : (c22RankTwentySelectedFourierResidues E 0 ∩
        c22RankTwentySelectedFourierResidues E 1).card ≠ 0 :=
      fun hw => c22Actual_rankTwenty_fiveThree_wzero_false q E hCyc hLeft hRight hRank hr he hw
    exact Or.inr ⟨hr,he,by omega⟩

/-- Normalize only the shore tags, not the physical root or base labels. -/
theorem c22Actual_rankTwenty_exists_threeFive_overlap_one
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    ∃ F : Finset FourierTag22, (F = E ∨ F = swapSelected22 E) ∧
      C22ActualProperBalancedCyclicFlat q F ∧
      F.toLeft.card = 11 ∧ F.toRight.card = 11 ∧
      (c22PhysicalProjectiveDecone q).centralRank F = 20 ∧
      c22RankTwentyFourierMinoritySize F = 3 ∧ c22RankTwentyCoordinateMinoritySize F = 5 ∧
      (c22RankTwentySelectedCoordinateResidues F 0 ∩
        c22RankTwentySelectedCoordinateResidues F 1).card = 1 := by
  rcases c22Actual_rankTwenty_minority_sizes_and_relevant_overlap_one q E hCyc hLeft hRight hRank
    with ⟨hr,he,hw⟩ | ⟨hr,he,hw⟩
  · exact ⟨E,Or.inl rfl,hCyc,hLeft,hRight,hRank,hr,he,hw⟩
  · let F := swapSelected22 E
    have hCycF : C22ActualProperBalancedCyclicFlat q F :=
      c22_actualCyclicFlat_swapSelected q E hCyc
    have hLeftF : F.toLeft.card = 11 :=
      (c22RankTwenty_selectedCoordinateResidueCards_add F).symm.trans
        (by simpa only [F, c22RankTwenty_selectedCoordinateResidues_swap] using
          (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight)
    have hRightF : F.toRight.card = 11 :=
      (c22RankTwenty_selectedFourierResidueCards_add F).symm.trans
        (by simpa only [F, c22RankTwenty_selectedFourierResidues_swap] using
          (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft)
    have hRankF : (c22PhysicalProjectiveDecone q).centralRank F = 20 :=
      (c22Actual_centralRank_swapSelected22 q E).trans hRank
    have hrF : c22RankTwentyFourierMinoritySize F = 3 := by
      simpa only [F, c22RankTwenty_fourierMinoritySize_swap] using he
    have heF : c22RankTwentyCoordinateMinoritySize F = 5 := by
      simpa only [F, c22RankTwenty_coordinateMinoritySize_swap] using hr
    have hwF : (c22RankTwentySelectedCoordinateResidues F 0 ∩
        c22RankTwentySelectedCoordinateResidues F 1).card = 1 :=
      (congrArg Finset.card
        (c22RankTwenty_swapped_coordinate_shared_and_absent_eq_original_fourier E).1).trans hw
    exact ⟨F,Or.inr rfl,hCycF,hLeftF,hRightF,hRankF,hrF,heF,hwF⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
