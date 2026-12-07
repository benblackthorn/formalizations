-- Redundant public imports removed for the Hadamard counting supplement.
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Analysis.GaussianMeasure.creation_energy_bound_even_smooth
public import Submission.Commons.Analysis.GaussianMeasure.creation_energy_bound_even_of_smooth
public import Submission.Commons.Analysis.GaussianMeasure.creation_energy_bound_even_transport

@[expose] public section

open MeasureTheory Real
open scoped Real Topology InnerProductSpace

/-!
# Weighted energy inequality for even functions

Let `f` and `u` be even `C²` functions on a finite-dimensional real inner
product space, with `D²f ⪰ 2π·Id` and `f - π‖·‖²` convex. The first two
derivatives of `f` and the value and first two derivatives of `u` have
polynomial growth. For the weighted operator `Lu = -Δu + ⟪∇f, ∇u⟫`, the
estimate is
`4π ∫ ‖∇u‖² e^{-f} ≤ ∫ (Lu)² e^{-f}`.

For smooth `u`, weighted integration by parts gives the Bochner
identity. The Brascamp–Lieb bound on the odd components of `∇u`
controls the Hessian term. The bound on `D²f` controls the second
term. The proof extends to `C²` functions and transports the
estimate along an orthonormal-basis isometry.
-/

namespace Commons.Analysis.GaussianMeasure

noncomputable section

theorem creation_energy_bound_even {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (f u : E → ℝ) (hf : ContDiff ℝ 2 f) (hfe : ∀ x, f (-x) = f x) (hH : ∀ x v : E, 2 * Real.pi * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v) (hconv : ConvexOn ℝ Set.univ (fun x => f x - Real.pi * ‖x‖ ^ 2)) (hgf : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x v : E, |fderiv ℝ f x v| ≤ C * (1 + ‖x‖) ^ N * ‖v‖ ∧ |fderiv ℝ (fderiv ℝ f) x v v| ≤ C * (1 + ‖x‖) ^ N * ‖v‖ ^ 2) (hu : ContDiff ℝ 2 u) (hueven : ∀ x, u (-x) = u x) (hgu : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x v : E, |u x| ≤ C * (1 + ‖x‖) ^ N ∧ |fderiv ℝ u x v| ≤ C * (1 + ‖x‖) ^ N * ‖v‖ ∧ |fderiv ℝ (fderiv ℝ u) x v v| ≤ C * (1 + ‖x‖) ^ N * ‖v‖ ^ 2) : 4 * Real.pi * (∫ x, ‖fderiv ℝ u x‖ ^ 2 * Real.exp (-(f x))) ≤ (∫ x, (- Laplacian.laplacian u x + inner ℝ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)) ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x))) ^ 2 * Real.exp (-(f x))) := by
  exact Commons.Analysis.GaussianMeasure.creation_energy_bound_even_transport
    (fun n f' u' hf' hfe' hH' hconv' hgf' hu' hueven' hgu' =>
      Commons.Analysis.GaussianMeasure.creation_energy_bound_even_of_smooth
        (fun f'' u'' hf'' hfe'' hH'' hconv'' hgf'' hu3'' hueven'' hgu3'' =>
          Commons.Analysis.GaussianMeasure.creation_energy_bound_even_smooth
            f'' u'' hf'' hfe'' hH'' hconv'' hgf'' hu3'' hueven'' hgu3'')
        f' u' hf' hfe' hH' hconv' hgf' hu' hueven' hgu')
    f u hf hfe hH hconv hgf hu hueven hgu

end
end Commons.Analysis.GaussianMeasure
