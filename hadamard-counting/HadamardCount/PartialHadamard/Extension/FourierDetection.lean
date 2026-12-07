/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.GoodExtension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Step 1 of the proof of Lemma 4.2: Fourier detection of extensions

Expanding `2^n ∏_j cos(c_j · θ - i v_j)` over all sign vectors `x` and integrating over
`[-π, π]^k` keeps exactly the `x` orthogonal to every row of `A`:
`∫_{[-π,π]^k} ∏_j cos(c_j · θ - i v_j) dθ = (2π)^k 2^(-n) ∑_{Ax=0} e^(x·v)`
(`fullTorus_detection`).
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory

/-- The inner product of row `i` of `A` with the sign vector `x`, as an integer. -/
@[expose]
def extensionRowDotInt {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (x : Fin n → Bool) (i : Fin k) : ℤ :=
  ∑ j, A i j * extensionSign (x j)

/-- The term `e^(x·v) ∏_i e^(i (Ax)_i θ_i)` of the sign vector `x` in the expansion of the
integrand. -/
@[expose]
noncomputable def wordPhase {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (x : Fin n → Bool) (v : Fin n → ℝ) (θ : Fin k → ℝ) : ℂ :=
  Complex.exp (extensionDot x v) *
    ∏ i, Complex.exp ((Complex.I * (extensionRowDotInt A x i : ℂ)) * (θ i : ℂ))

private theorem signExp_pair (a b : ℝ) :
    (∑ x : Bool, Complex.exp (((extensionSign x : ℤ) : ℂ) *
      ((b : ℂ) + Complex.I * (a : ℂ)))) =
    (2 : ℂ) * Complex.cos ((a : ℂ) - Complex.I * (b : ℂ)) := by
  rw [Fintype.sum_bool]
  have htrue : extensionSign true = 1 := rfl
  have hfalse : extensionSign false = -1 := rfl
  simp only [htrue, hfalse, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, Complex.cos]
  have hpos : ((a : ℂ) - Complex.I * (b : ℂ)) * Complex.I =
      (b : ℂ) + Complex.I * (a : ℂ) := by
    calc
      _ = (a : ℂ) * Complex.I - (b : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hneg : -((a : ℂ) - Complex.I * (b : ℂ)) * Complex.I =
      -((b : ℂ) + Complex.I * (a : ℂ)) := by
    rw [neg_mul, hpos]
  rw [hpos, hneg]
  ring

private theorem signExp_prod {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (x : Fin n → Bool) (v : Fin n → ℝ) (θ : Fin k → ℝ) :
    (∏ j : Fin n, Complex.exp (((extensionSign (x j) : ℤ) : ℂ) *
      ((v j : ℂ) + Complex.I * (columnPhase A θ j : ℂ)))) =
    wordPhase A x v θ := by
  rw [wordPhase, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [columnPhase, extensionRowDotInt, extensionDot]
  push_cast
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- `2^n ∏_j cos(c_j · θ - i v_j)` is the sum of `wordPhase` over all sign vectors. -/
theorem tilt_cosine_expansion {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (v : Fin n → ℝ) (θ : Fin k → ℝ) :
    (2 : ℂ)^n * tiltIntegrand A v θ =
      ∑ x : Fin n → Bool, wordPhase A x v θ := by
  classical
  let g := fun (j : Fin n) (b : Bool) =>
    Complex.exp (((extensionSign b : ℤ) : ℂ) *
      ((v j : ℂ) + Complex.I * (columnPhase A θ j : ℂ)))
  calc
    _ = ∏ j : Fin n, (2 : ℂ) *
        Complex.cos ((columnPhase A θ j : ℂ) - Complex.I * (v j : ℂ)) := by
      simp [tiltIntegrand, Finset.prod_mul_distrib]
    _ = ∏ j : Fin n, ∑ b : Bool, g j b := by
      apply Finset.prod_congr rfl
      intro j hj
      exact (signExp_pair (columnPhase A θ j) (v j)).symm
    _ = ∑ x : Fin n → Bool, ∏ j : Fin n, g j (x j) := by
      exact Fintype.prod_sum g
    _ = _ := Finset.sum_congr rfl (fun x _ => signExp_prod A x v θ)

/-- Lebesgue measure on `[-π, π]`. -/
@[expose]
noncomputable def torusCoordinateMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (-Real.pi) Real.pi)

private instance : IsFiniteMeasure torusCoordinateMeasure := by
  constructor
  rw [torusCoordinateMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact isCompact_Icc.measure_lt_top

/-- Product of Lebesgue measures restricted in each coordinate to `[-π, π]`. -/
@[expose]
noncomputable def torusMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => torusCoordinateMeasure)

private theorem single_detector (a : ℤ) :
    (∫ t : ℝ, Complex.exp ((Complex.I * (a : ℂ)) * (t : ℂ))
      ∂torusCoordinateMeasure) =
      if a = 0 then (2 : ℂ) * Real.pi else 0 := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  unfold torusCoordinateMeasure
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hπ]
  by_cases h : a = 0
  · subst a
    simp [intervalIntegral.integral_const, sub_eq_add_neg, two_mul]
  · rw [ite_eq_right h, integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (by
      exact_mod_cast h))]
    have hplus : Complex.exp ((Complex.I * (a : ℂ)) * (Real.pi : ℂ)) =
        (-1 : ℂ)^a := by
      rw [show Complex.I * (a : ℂ) * (Real.pi : ℂ) =
        (a : ℂ) * ((Real.pi : ℂ) * Complex.I) by
          ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hminus : Complex.exp ((Complex.I * (a : ℂ)) * ((-Real.pi : ℝ) : ℂ)) =
        (-1 : ℂ)^a := by
      push_cast
      rw [show Complex.I * (a : ℂ) * (-(Real.pi : ℂ)) =
        (a : ℂ) * (-((Real.pi : ℂ) * Complex.I)) by ring, Complex.exp_int_mul,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      simp
    rw [hplus, hminus, sub_self, zero_div]

private theorem integrable_wordPhase {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (x : Fin n → Bool) (v : Fin n → ℝ) :
    Integrable (fun θ => wordPhase A x v θ) (torusMeasure k) := by
  unfold wordPhase torusMeasure
  let f (i : Fin k) (θ : ℝ) :=
    Complex.exp ((Complex.I * (extensionRowDotInt A x i : ℂ)) * (θ : ℂ))
  have hf (i : Fin k) : Integrable (f i) torusCoordinateMeasure :=
    (show Continuous (f i) by dsimp [f]; fun_prop).integrableOn_Icc
  exact (Integrable.fintype_prod (f := f) (μ := fun _ => torusCoordinateMeasure)
    hf).const_mul _

private theorem integralWord {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (x : Fin n → Bool) (v : Fin n → ℝ) :
    (∫ θ, wordPhase A x v θ ∂torusMeasure k) =
      if x ∈ extensionWords A then Complex.exp (extensionDot x v) * ((2 : ℂ) * Real.pi)^k
      else 0 := by
  unfold wordPhase torusMeasure
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (μ := fun _ : Fin k => torusCoordinateMeasure)
    (fun (i : Fin k) (θ : ℝ) =>
      Complex.exp ((Complex.I * (extensionRowDotInt A x i : ℂ)) * (θ : ℂ)))]
  simp_rw [single_detector]
  by_cases hx : x ∈ extensionWords A
  · have hh : ∀ i, extensionRowDotInt A x i = 0 := by
      simpa only [extensionWords, Finset.mem_filter, Finset.mem_univ, true_and,
        extensionRowDotInt] using hx
    simp [hx, hh]
  · have hh : ∃ i, extensionRowDotInt A x i ≠ 0 := by
      simpa only [extensionWords, Finset.mem_filter, Finset.mem_univ, true_and,
        extensionRowDotInt, not_forall] using hx
    obtain ⟨i, hi⟩ := hh
    rw [ite_eq_right hx, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

/-- The Fourier formula on `[-π, π]^k`: the integral of `∏_j cos(c_j · θ - i v_j)` is
`(2π)^k · 2^(-n) ∑_{Ax=0} e^(x·v)`. -/
theorem fullTorus_detection {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (v : Fin n → ℝ) :
    (∫ θ, tiltIntegrand A v θ ∂torusMeasure k) =
      ((2 : ℂ) * Real.pi)^k * (extensionMass A v : ℂ) := by
  classical
  have h := congrArg (fun F : (Fin k → ℝ) → ℂ =>
      ∫ θ, F θ ∂torusMeasure k)
    (funext (fun θ => tilt_cosine_expansion A v θ))
  change (∫ θ, (2 : ℂ)^n * tiltIntegrand A v θ
      ∂torusMeasure k) =
    ∫ θ, ∑ x : Fin n → Bool, wordPhase A x v θ
      ∂torusMeasure k at h
  rw [integral_const_mul, integral_finsetSum _ (fun x _ => integrable_wordPhase A x v)]
    at h
  simp_rw [integralWord A _ v] at h
  have hsum :
      (∑ x : Fin n → Bool,
        if x ∈ extensionWords A then Complex.exp (extensionDot x v) * ((2 : ℂ)*Real.pi)^k
        else 0) = ((2 : ℂ)*Real.pi)^k * (∑ x ∈ extensionWords A,
          Complex.exp (extensionDot x v)) := by
    rw [Finset.mul_sum]
    have hS : extensionWords A = Finset.univ.filter (fun x => x ∈ extensionWords A) := by simp
    conv_rhs => rw [hS, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hx' : x ∈ extensionWords A
    · simp only [ite_eq_left hx', mul_comm]
    · simp only [ite_eq_right hx']
  rw [hsum] at h
  unfold extensionMass
  push_cast
  apply (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)))
  rw [h]
  field_simp

end HadamardCount.PartialHadamard
