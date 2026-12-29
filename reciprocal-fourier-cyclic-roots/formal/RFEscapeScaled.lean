module

public import RFEscapePair
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)

/-- Weighted sum of ratios of form values outside the circuit. -/
noncomputable abbrev tail (C : Circuit I E) (η : I → ℂ) (z y : E) :=
  ∑ j ∈ C.Rᶜ, η j * (C.ell j y / C.ell j z)

theorem scaled_dlog (w : I → ℂ) (z y : E) (s : ℂ) :
    D.omega w z (s • y) =
      (∑ i ∈ D.R, w i * (s * D.row i y / D.row i z)) + s * tail D w z y := by
  rw [D.omega_apply, ← Finset.sum_add_sum_compl D.R]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    change _ = w i * (s * (D.c i / D.w i * D.ell i y) / (D.c i / D.w i * D.ell i z))
    rw [map_smul, smul_eq_mul, mul_left_comm s (D.c i / D.w i),
      mul_div_mul_left _ _ (div_ne_zero (D.c_ne i hi) (D.w_ne i))]
  · rw [tail, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv]
    ring

theorem pair_relation (w : I → ℂ) (z y : E) (ho : D.Ordinary z) (hc : D.omega w z = 0)
    (i : I) (hi : i ∈ D.R) (hne : i ≠ P.a) (hy : D.row i y = 1)
    (hoff : ∀ j ∈ D.R, j ≠ i → j ≠ P.a → D.row j y = 0) :
    D.row P.a z / D.row i z * w i =
      -(w P.a * D.row P.a y) - D.row P.a z * tail D w z y := by
  have hs := scaled_dlog (D := D) w z y (D.row P.a z)
  have hn : D.row P.a z ≠ 0 := mt (D.row_zero P.a P.anchor z).mp (ho P.a)
  have hsum := sum_two P i hi hne (fun j => w j * (D.row P.a z * D.row j y / D.row j z))
    (by
      intro j hj hji hja
      rw [hoff j hj hji hja, mul_zero, zero_div, mul_zero])
  rw [hc, LinearMap.zero_apply, hsum, hy, mul_one, mul_div_cancel_left₀ _ hn] at hs
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
  rw [mul_comm _ (w i), add_right_comm]
  exact hs.symm

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
