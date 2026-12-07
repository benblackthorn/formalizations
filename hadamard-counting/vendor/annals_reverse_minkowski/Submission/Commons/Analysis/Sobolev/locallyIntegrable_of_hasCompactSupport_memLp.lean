-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
/- Modified for Lean 4.36.0 and the Lean module system. -/
-- Modified for the Hadamard counting supplement. The local-integrability theorem omits compact
-- support and is named `locallyIntegrable_of_memLp_euclidean`.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

namespace Commons.Analysis.Sobolev

/-- If `f : E → F` is in `L^p` (`p ≥ 1`) with respect to Lebesgue measure on a
finite-dimensional real inner product space `E`, then `f` is locally integrable.

Lebesgue measure on a finite-dimensional real inner-product space is locally finite.
`MeasureTheory.MemLp.locallyIntegrable` gives local integrability from `f ∈ Lᵖ` and `p ≥ 1`. -/
theorem locallyIntegrable_of_memLp_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] {f : E → F} {p : ℝ} (hp : 1 ≤ p) (hf : MeasureTheory.MemLp f (ENNReal.ofReal p) MeasureTheory.volume) : MeasureTheory.LocallyIntegrable f MeasureTheory.volume := by
  exact hf.locallyIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)

end Commons.Analysis.Sobolev
