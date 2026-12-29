module

public import Cyc22ActualRankTwentyTwoSiteExclusion

public section

/-! Transfer only the width-two rank-twenty exclusion across the actual C22 shore exchange. The
labels swap tags at unchanged sites and the primitive root q is unchanged. No three-site,
general rank-twenty, family or count claim. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem c22RankTwenty_selectedFourierResidues_swap (E : Finset FourierTag22) (s : Fin 2) :
    c22RankTwentySelectedFourierResidues (swapSelected22 E) s =
      c22RankTwentySelectedCoordinateResidues E s := by
  ext r
  simp only [c22RankTwentySelectedFourierResidues, c22RankTwentySelectedCoordinateResidues,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_swapSelected22]; rfl

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
