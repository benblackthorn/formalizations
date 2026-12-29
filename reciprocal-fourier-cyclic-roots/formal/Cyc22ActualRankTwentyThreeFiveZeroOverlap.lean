module

public import Cyc22ActualRankTwentyWzeroGeometricMoments

public section

/-! Close the actual forward (r,e)=(3,5), w=0 rank-twenty branch. The original input/output
chart existence supplies the actual geometric moments. The separate literal two-plane
contradiction then consumes those moments at the same q. No inverse orientation, w=1, total
rank-twenty exclusion, family, numeric claim, data, or build. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Actual_rankTwenty_threeFive_wzero_false
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hr : c22RankTwentyFourierMinoritySize E = 3)
    (he : c22RankTwentyCoordinateMinoritySize E = 5)
    (hw : (c22RankTwentySelectedCoordinateResidues E 0 ∩
      c22RankTwentySelectedCoordinateResidues E 1).card = 0) : False := by
  apply c22Actual_rankTwenty_threeFive_wzero_false_of_moments q E hCyc hLeft hRight hRank hr he hw
  obtain ⟨P⟩ := c22Actual_rankTwenty_localInputTwoPlane q E hLeft hRight hRank
  obtain ⟨C⟩ := P.exists_localOutputTwoPlane hLeft hRight hRank
  let F0 := c22RankTwentySelectedFourierResidues E 0
  let F1 := c22RankTwentySelectedFourierResidues E 1
  have hTotal : F0.card+F1.card=11 := (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight
  have hMin : min F0.card F1.card = 3 := hr
  rcases le_total F0.card F1.card with h01 | h10
  · have hB : F0.card = 3 := (min_eq_left h01).symm.trans hMin
    have hA : F1.card = 8 := by omega
    exact c22Actual_rankTwenty_wzero_geometric_moments_of_local_output_plane
      C hLeft hRight hRank 1 0 (by decide) hA hB he hw
  · have hB : F1.card = 3 := (min_eq_right h10).symm.trans hMin
    have hA : F0.card = 8 := by omega
    exact c22Actual_rankTwenty_wzero_geometric_moments_of_local_output_plane
      C hLeft hRight hRank 0 1 (by decide) hA hB he hw

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
