/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.PartialHadamard.Extension.TiltCosine
public import HadamardCount.PartialHadamard.Extension.ConvexExtension
public import HadamardCount.PartialHadamard.Extension.GoodExtension

/-!
# Bounds on the integrand `∏_j cos(c_j · θ - i v_j)`

The bounds for one column, multiplied over the columns: if every column outside `S` has
`|c_j · θ| ≤ π/4`, the integrand is at most `e^(‖v‖²) e^(-V_S(θ))` in absolute value; at
`v = 0` on the major region it equals `e^(-V_∅(θ))`; and for `‖v‖_∞ ≤ 1` it is at most
`exp(-Ψ_k(θ)/2 + 0.7 ‖v‖²)`.
-/

public section

namespace HadamardCount.PartialHadamard

/-- The weight `e^(-V_S(θ))` on the product space `Fin k → ℝ`. -/
@[expose]
noncomputable def convexExtensionProductWeight {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (θ : Fin k → ℝ) : ℝ :=
  Real.exp (-∑ j ∈ Finset.univ \ S, convexExtension (columnPhase A θ j))

private theorem convexExtension_cos_eq_weight (x : ℝ) (hx : |x| ≤ Real.pi/4) :
    Real.cos x = Real.exp (-convexExtension x) := by
  have hh : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨
    by linarith [(abs_le.mp hx).1, Real.pi_pos],
    by linarith [(abs_le.mp hx).2, Real.pi_pos]⟩
  rw [convexExtension_eq_neg_log_cos x hx, neg_neg, Real.exp_log hh]

/-- If every column outside `S` has `|c_j · θ| ≤ π/4`, then
`|∏_j cos(c_j · θ - i v_j)| ≤ e^(‖v‖²) e^(-V_S(θ))`, for every real `v`. -/
theorem tilt_norm_le_convexExtensionProduct {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (v : Fin n → ℝ) (θ : Fin k → ℝ)
    (hsmall : ∀ j ∉ S, |columnPhase A θ j| ≤ Real.pi/4) :
    ‖tiltIntegrand A v θ‖ ≤
      Real.exp (squaredNorm v) * convexExtensionProductWeight A S θ := by
  classical
  let p (j : Fin n) := convexExtension (columnPhase A θ j)
  have hsum : (∑ j : Fin n, if j∈S then 0 else p j) = ∑ j ∈ Finset.univ \ S, p j := by
    rw [show Finset.univ \ S = (Finset.univ : Finset (Fin n)).filter (fun j => j ∉ S) by
      ext; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j ∈ S <;> simp [h]
  unfold tiltIntegrand
  rw [norm_prod]
  calc
    _ ≤ ∏ j, Real.exp ((v j)^2 - if j∈S then 0 else p j) := by
      apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
      intro j hj
      by_cases h : j∈S
      · rw [ite_eq_left h, sub_zero]
        exact (tilted_cos_norm_le_cosh _ _).trans ((Real.cosh_le_exp_half_sq _).trans
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (v j)])))
      · rw [ite_eq_right h, Real.exp_sub]
        have hh := tilted_cos_norm_le_major (columnPhase A θ j) (v j) (hsmall j h)
        rw [convexExtension_cos_eq_weight _ (hsmall j h)] at hh
        change _ ≤ Real.exp ((v j)^2) / Real.exp (convexExtension
          (columnPhase A θ j))
        simpa only [div_eq_mul_inv, Real.exp_neg, mul_comm] using hh
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_sub_distrib, hsum, Real.exp_sub]
      unfold convexExtensionProductWeight squaredNorm
      rw [Real.exp_neg, div_eq_mul_inv]

/-- If every column has `|c_j · θ| ≤ π/4`, the real part of the integrand at `v = 0` equals
`e^(-V_∅(θ))`. -/
theorem tilt_zero_eq_convexExtensionProduct {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (θ : Fin k → ℝ) (hsmall : ∀ j, |columnPhase A θ j| ≤ Real.pi/4) :
    (tiltIntegrand A (fun _ => 0) θ).re = convexExtensionProductWeight A ∅ θ := by
  classical
  unfold tiltIntegrand convexExtensionProductWeight
  have he :
      (∏ j : Fin n, Complex.cos ((columnPhase A θ j : ℂ) -
        Complex.I * ((0 : ℝ) : ℂ))) =
        Complex.ofReal (∏ j : Fin n,
          Real.exp (-(convexExtension (columnPhase A θ j)))) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j hj
    simpa only [Complex.ofReal_cos, Complex.ofReal_zero, mul_zero, sub_zero] using
      congrArg (fun z : ℝ => (z : ℂ)) (convexExtension_cos_eq_weight _ (hsmall j))
  rw [he, Complex.ofReal_re, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sdiff_empty]

/-- For `‖v‖_∞ ≤ 1`, `|∏_j cos(c_j · θ - i v_j)| ≤ exp(-Ψ_k(θ)/2 + 0.7 ‖v‖²)`, where
`Ψ_k(θ)` is the phase sum `phaseSum A θ`. -/
theorem tilt_norm_le_phaseSum {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v : Fin n → ℝ) (θ : Fin k → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    ‖tiltIntegrand A v θ‖ ≤
      Real.exp (-(phaseSum A θ)/2 + (7/10 : ℝ)*squaredNorm v) := by
  unfold tiltIntegrand phaseSum
  rw [norm_prod]
  calc
    _ ≤ ∏ j, Real.exp (-(Real.sin (columnPhase A θ j))^2/2 +
        (7/10 : ℝ)*(v j)^2) :=
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
        (fun j _ => tilted_cos_norm_le_outer _ _ (hv j))
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have hs :
          (∑ j : Fin n, -(Real.sin (columnPhase A θ j))^2/2) =
            -(∑ j : Fin n, (Real.sin (columnPhase A θ j))^2)/2 := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
      exact congrArg (fun x : ℝ => x + (7/10 : ℝ)*squaredNorm v) hs

end HadamardCount.PartialHadamard
