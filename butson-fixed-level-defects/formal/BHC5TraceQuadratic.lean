module

public import BHC5TracePeak

public section

/-! Second-order polynomial only. The skew-Hermitian tangent, its
zero trace, the actual exponential chart and analytic remainder are
not inferred from the spectral peak. No Haar asymptotic is asserted. -/

noncomputable section
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι]

/-- Squared Hilbert–Schmidt norm as a sum over entries. -/
@[expose] def energy (X : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

/-- Quadratic trace loss given by half the energy divided by the matrix dimension. -/
@[expose] def curvature (X : Matrix ι ι ℂ) : ℝ := energy X / (2 * (Fintype.card ι : ℝ))

private theorem cast_sum (f : ι → ℝ) :
    ((∑ i, f i : ℝ) : ℂ) = ∑ i, (f i : ℂ) :=
  map_sum Complex.ofRealHom f Finset.univ

theorem gram_trace (X : Matrix ι ι ℂ) :
    (X * X.conjTranspose).trace = (energy X : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, energy, cast_sum]

variable [DecidableEq ι]

theorem skew_trace {X : Matrix ι ι ℂ} (skew : X.conjTranspose = -X) :
    (X ^ 2).trace = -(energy X : ℂ) := by
  have h := gram_trace X
  rw [skew, mul_neg, Matrix.trace_neg] at h
  rw [pow_two, ← h, neg_neg]

end Butson.SheetMeasure
end
