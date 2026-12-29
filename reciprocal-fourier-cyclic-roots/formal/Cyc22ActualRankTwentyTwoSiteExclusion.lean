module

public import Cyc22ActualRankTwentyTwoSiteProjection
public import Cyc22ActualRankTwentyDeltaMateFullSupport

public section

/-! The actual rank-twenty two-site Fourier-parity branch of the balanced C22 midpoint only. The
actual selected two-site projection is onto, and both literal coordinate parity masks are
nonempty by the same nonzero selected relation. Its delta mate cannot fit the nine tags of the
other Fourier parity. No three-site, lattice, general rank-twenty, census, or length conclusion.
-/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- The input is the original proper balanced cyclic flat and an actual
width-two Fourier parity, not a swapped or relabelled support profile. -/
theorem c22Actual_rankTwenty_fourierParity_card_ne_two
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank20 : (c22PhysicalProjectiveDecone q).centralRank E = 20) (s : Fin 2) :
    (c22RankTwentySelectedFourierResidues E s).card ≠ 2 := by
  classical
  intro hCard
  obtain ⟨j0, j1, _, hTwo⟩ := Finset.card_eq_two.mp hCard
  obtain ⟨d0, d1, hRel0, hRel1, hSel0, hSel1, hRead0, _, hMinor⟩ :=
    c22Actual_exists_rankTwenty_twoSiteProjectionDirections q E hCyc hLeft hRight
      hRank20 s j0 j1 hTwo
  have hMinorNe : c22RankTwentyDeltaMinor d0 d1 s j0 j1 ≠ 0 := by
    rw [hMinor]
    exact one_ne_zero
  have hd0 : d0 ≠ 0 := by
    intro hd
    have hZero := congrFun hd (Sum.inr (c22ActualSiteAtCRT s j0))
    change c22RankTwentyFourierSlice d0 s j0 = 0 at hZero
    have hOne : c22RankTwentyFourierSlice d0 s j0 = 1 := congrArg Prod.fst hRead0
    exact zero_ne_one (hZero.symm.trans hOne)
  have hNonempty (t : Fin 2) : (c22RankTwentySelectedCoordinateResidues E t).Nonempty := by
    obtain ⟨a, haE, haParity, _⟩ :=
      (c22Actual_nonzeroRelation_live_each_shore_parity_of_width_le_eleven q E hCyc
        hLeft.le hRight.le d0 hd0 hRel0 hSel0 t).1
    have ht : c22ActualSiteParity a = t := Fin.ext haParity
    have hSite : c22ActualSiteAtCRT (c22ActualSiteParity a) (c22ActualSiteResidue a) = a :=
      c22ActualSiteCRTEquiv.left_inv a
    rw [ht] at hSite
    refine ⟨c22ActualSiteResidue a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hSite]
    exact haE
  exact c22Actual_rankTwenty_widthEleven_false_of_supplied_projection_minor q E d0 d1
    hRel0 hRel1 hSel0 hSel1 s j0 j1 hTwo hMinorNe hLeft hRight (hNonempty 0) (hNonempty 1)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
