module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Complex.BigOperators

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton

open scoped BigOperators Matrix ComplexOrder

private theorem mean_bound {d m : ℕ} (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i, f i = (d : ℝ) * m) :
    ∏ i, f i ≤ (m : ℝ)^d := by
  by_cases hd : d = 0
  · subst d
    simp
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hu : (∑ _i : Fin d, (1 : ℝ)) = d := by simp
  have hm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin d => 1) f
    (fun _ _ => zero_le_one) (by rw [hu]; exact hp) (fun i _ => hf i)
  simp only [Real.rpow_one, one_mul, hu, hs, mul_div_cancel_left₀ _ hp.ne'] at hm
  have hn : 0 ≤ ∏ i, f i := Finset.prod_nonneg fun i _ => hf i
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hn _) hm d
  rwa [Real.rpow_inv_natCast_pow hn hd] at h

/-- Squared determinant bounded by the d-th power of the mean squared
row norm. The trace hypothesis also permits zeros in paired rows. -/
theorem gram_mean_bound {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ht : (Aᴴ * A).trace = (d : ℂ) * m) :
    ‖A.det‖^2 ≤ (m : ℝ)^d := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A
  have htr : (∑ i, h.1.eigenvalues i) = (d : ℝ) * m := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    exact h.1.trace_eq_sum_eigenvalues.symm.trans ht
  have hd : ‖A.det‖^2 = ∏ i, h.1.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    refine Eq.trans ?_ h.1.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul']
    simp only [Complex.ofReal_pow]
  rw [hd]
  exact mean_bound _ h.eigenvalues_nonneg htr

theorem unit_entry_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ha : ∀ i j, ‖A i j‖ = 1) :
    (Aᴴ * A).trace = (d : ℂ) * d := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.conj_mul', ha, nsmul_eq_mul]

theorem unit_entry_bound {d p : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ha : ∀ i j, ‖A i j‖ = 1) (hd : d ≤ p) :
    ‖A.det‖^2 ≤ (p : ℝ)^d :=
  (gram_mean_bound A (unit_entry_trace A ha)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) _)

end Legendre.Kary.Signed.C2pNewton
