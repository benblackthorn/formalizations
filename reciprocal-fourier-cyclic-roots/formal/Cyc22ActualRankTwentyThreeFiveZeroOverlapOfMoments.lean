module

public import Cyc22ActualRankTwentyLiteralBProjection
public import Cyc22ActualRankTwentyCoordinateOverlapAtMostOne

public section

/-! Actual forward-oriented rank-twenty (3,5), w=0 endpoint, with the one remaining geometric
residue moment input explicit. The literal minority sizes are those of the narrowed orientation,
and w=0 means the original coordinate residue masks are disjoint. Project the actual selected
relation kernel to the minority Fourier mask, orient the two actual time labels, and use the
full-center Paley grid obstruction on the whole plane. This does not discharge the geometric
moments, the inverse (5,3) orientation, or the w=1 branch. No global rank-twenty or family
claim. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Actual_rankTwenty_threeFive_wzero_false_of_moments
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hr : c22RankTwentyFourierMinoritySize E = 3)
    (he : c22RankTwentyCoordinateMinoritySize E = 5)
    (hw : (c22RankTwentySelectedCoordinateResidues E 0 ∩
      c22RankTwentySelectedCoordinateResidues E 1).card = 0) :
    let U := c22RankTwentySelectedCoordinateResidues E 0
    let V := c22RankTwentySelectedCoordinateResidues E 1
    C22Rank20DisjointMinusMaskGeometric (c22Rank20DisjointSmallerOutput U V) → False := by
  intro U V hGeom
  let F0 := c22RankTwentySelectedFourierResidues E 0
  let F1 := c22RankTwentySelectedFourierResidues E 1
  have hTime : F0.card + F1.card = 11 :=
    (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight
  have hMin : min F0.card F1.card = 3 := hr
  have hW : (U ∩ V).card = 0 := hw
  have hDisjoint : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro y hyU hyV
    have hy := Finset.mem_inter.mpr ⟨hyU,hyV⟩
    rw [Finset.card_eq_zero.mp hW] at hy
    exact Finset.notMem_empty y hy
  rcases le_total F0.card F1.card with h01 | h10
  · have hB : F0.card = 3 := (min_eq_left h01).symm.trans hMin
    have hA : F1.card = 8 := by omega
    obtain ⟨P,hDim,hRaw⟩ := c22Actual_rankTwenty_exists_raw_literal_B_plane
      q E hCyc hLeft hRight hRank 1 0 (by decide)
    exact c22Rank20_disjoint_threeFive_false_of_raw_plane_and_moments
      (c22ActualCRTPrimeRoot q) (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
      F1 F0 U V hA hB P hDim.ge hDisjoint he hGeom hRaw
  · have hB : F1.card = 3 := (min_eq_right h10).symm.trans hMin
    have hA : F0.card = 8 := by omega
    obtain ⟨P,hDim,hRaw⟩ := c22Actual_rankTwenty_exists_raw_literal_B_plane
      q E hCyc hLeft hRight hRank 0 1 (by decide)
    exact c22Rank20_disjoint_threeFive_false_of_raw_plane_and_moments
      (c22ActualCRTPrimeRoot q) (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
      F0 F1 U V hA hB P hDim.ge hDisjoint he hGeom hRaw

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
