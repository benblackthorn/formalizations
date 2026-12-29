module

public import Cyc22LiteralResidualUniformEulerValue

public section

/-! Scalar normalization of the actual C22 Euler premise, with the entire literal residual sum
left unevaluated. The correction is signed on the beta side; the corresponding Euler-side
premise is positive. No hypothesis on Fourier ranks, sum certification, orbit fold, geometry,
count, or replay is added. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Total signed rank deficit over all ordered mask pairs. -/
@[expose] def c22LiteralResidualSignedSum (q : C22ProjectiveRoot) : ℤ :=
  ∑ p : C22OrderedSiteMasks, c22LiteralResidualSignedDeficit q p

theorem c22Physical_projectiveRankEuler_eq_uniformNumeral_add_literalResidual
    (q : C22ProjectiveRoot) :
    (c22PhysicalProjectiveDecone q).projectiveRankEuler =
      (-538257874440 : ℤ) + c22LiteralResidualSignedSum q := by
  rw [c22Physical_projectiveRankEuler_eq_uniform_add_literalResidual,
    c22LiteralResidualUniformEulerTerm_sum_value, c22LiteralResidualSignedSum]

/-- Replace the actual signed-degree premise by a premise on the actual
ordered residual pairs, without proving that premise. -/
theorem c22Physical_negProjectiveRankEuler_eq_betaNumeral_iff_residualNumeral
    (q : C22ProjectiveRoot) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) ↔
      c22LiteralResidualSignedSum q = (42949611584 : ℤ) := by
  rw [c22Physical_projectiveRankEuler_eq_uniformNumeral_add_literalResidual]
  constructor <;> intro h <;> omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
