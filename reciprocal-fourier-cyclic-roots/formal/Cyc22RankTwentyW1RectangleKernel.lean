module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

public section

/-! Literal complex kernel and row-pair equation of the C22 rank-twenty one-overlap rectangle.
No construction of a rectangle or comparison of signed exponent counts. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Sum of phases at affine combinations of a row and column over the minority set. -/
@[expose] def c22RankTwentyW1RectangleKernel (ζ : ℂ) (T : Finset (ZMod 11))
    (x j : ZMod 11) : ℂ :=
  ∑ t ∈ T, ζ ^ (t*j - (t-1)*x).val

/-- Independence of row differences from the column in the specified rectangle. -/
@[expose] def C22RankTwentyW1AdditiveRectangle (ζ : ℂ)
    (T C B : Finset (ZMod 11)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ j ∈ B, ∀ k ∈ B,
    c22RankTwentyW1RectangleKernel ζ T x j - c22RankTwentyW1RectangleKernel ζ T y j =
      c22RankTwentyW1RectangleKernel ζ T x k - c22RankTwentyW1RectangleKernel ζ T y k

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
