-- Modified for the Hadamard counting supplement. Import the product integral and Euclidean volume facts directly.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Commons.Analysis.GaussianMeasure

noncomputable section

/-- If each coordinate function is integrable, the integral of their product over
`EuclideanSpace ℝ ι` is the product of their one-dimensional integrals.
For arbitrary coordinate functions, the identity uses Lean's total Bochner integral,
which assigns zero to a nonintegrable integrand. -/
theorem integral_euclideanSpace_prod_coord_real {ι : Type*} [Fintype ι]
    (h : ι → ℝ → ℝ) :
    (∫ v : EuclideanSpace ℝ ι, ∏ j, h j (v j)) = ∏ j, ∫ x : ℝ, h j x := by
  have key : (∫ v : EuclideanSpace ℝ ι, ∏ j, h j (v j)) = ∫ w : ι → ℝ, ∏ j, h j (w j) := by
    have := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).integral_comp'
      (fun w : ι → ℝ ↦ ∏ j, h j (w j))
    simpa using this
  rw [key]
  exact integral_fintype_prod_volume_eq_prod (fun j ↦ h j)





end

end Commons.Analysis.GaussianMeasure
