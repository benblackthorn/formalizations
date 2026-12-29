module

public import Cyc22RankTwentyW1ThreeRowRectangleContradiction
public import Cyc22RankTwentyW1TwoRowCountEvaluation

public section

/-! Discharge the literal count comparison in the two-mask rectangle
contradiction. This does not construct a rectangle from an actual
Fourier block. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22RankTwentyW1_canonicalKernelCountInput :
    C22RankTwentyW1CanonicalKernelCountInput := by
  unfold C22RankTwentyW1CanonicalKernelCountInput
  intro ζ hζ j k h
  exact c22RankTwentyW1_twoRowExponentCount_eq_of_rowDiff_eq
    hζ c22RankTwentyW1CanonicalMinority j k h

theorem c22RankTwentyW1_no_three_by_three_additive_rectangle
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11) (T C B : Finset (ZMod 11))
    (hT : T = c22RankTwentyW1CanonicalMinority ∨ T = {3,7,8,9})
    (hC : C.card = 3) (hB : B.card = 3) (hDis : Disjoint C B)
    (hRec : C22RankTwentyW1AdditiveRectangle ζ T C B) : False :=
  c22RankTwentyW1_no_three_by_three_rectangle_of_two_masks
    c22RankTwentyW1_canonicalKernelCountInput ζ hζ T C B hT hC hB hDis hRec

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
