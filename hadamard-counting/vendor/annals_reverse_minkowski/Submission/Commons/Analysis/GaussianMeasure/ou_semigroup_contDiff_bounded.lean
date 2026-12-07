-- Modified for the Hadamard counting supplement. Share the polynomial growth estimates for Hermite products.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

@[expose] public section

set_option linter.style.haveILetI false

namespace Commons.Analysis.GaussianMeasure

open MeasureTheory Set Real Filter Polynomial
open scoped Real Topology Interval

noncomputable section









/-! ### The Gaussian kernel and its iterated derivatives -/



/-- Integrability of `z ^ i * exp (-(z ^ 2 / 2))`. -/
lemma integrable_pow_exp_neg_sq (i : ℕ) :
    Integrable (fun z : ℝ => z ^ i * Real.exp (-(z ^ 2 / 2))) := by
  have hs : (-1 : ℝ) < (i : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg i)
  have h1 : Integrable (fun z : ℝ => z ^ ((i : ℕ) : ℝ) * Real.exp (-(1/2 : ℝ) * z ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (s := ((i:ℕ):ℝ)) (by norm_num) hs
  refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
  show z ^ ((i:ℕ):ℝ) * Real.exp (-(1/2 : ℝ) * z^2) = z ^ i * Real.exp (-(z^2/2))
  rw [Real.rpow_natCast, show -(1/2 : ℝ) * z ^ 2 = -(z ^ 2 / 2) by ring]

lemma integrable_polynomial_mul_gaussian (P : ℝ[X]) :
    Integrable (fun z : ℝ => Polynomial.eval z P * Real.exp (-(z ^ 2 / 2))) := by
  have h : (fun z : ℝ => Polynomial.eval z P * Real.exp (-(z ^ 2 / 2)))
      = fun z => ∑ i ∈ Finset.range (P.natDegree + 1),
          P.coeff i * (z ^ i * Real.exp (-(z ^ 2 / 2))) := by
    funext z
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  apply integrable_finsetSum
  intro i _
  exact (integrable_pow_exp_neg_sq i).const_mul (P.coeff i)

lemma aeval_hermite_eq_eval_map (n : ℕ) (z : ℝ) :
    Polynomial.aeval z (Polynomial.hermite n)
      = ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).eval z := by
  rw [Polynomial.aeval_def, Polynomial.eval_map]

/-- A Hermite polynomial of order `n` grows at most like `(1 + |t|)^n`. -/
private lemma abs_aeval_hermite_le (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      |Polynomial.aeval t (Polynomial.hermite n)| ≤ M * (1 + |t|) ^ n := by
  refine ⟨∑ k ∈ Finset.range (n + 1),
      |(((Polynomial.hermite n).map (algebraMap ℤ ℝ)).coeff k)|, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun k _ => abs_nonneg _)
  · intro t
    rw [aeval_hermite_eq_eval_map]
    set q : ℝ[X] := (Polynomial.hermite n).map (algebraMap ℤ ℝ) with hq
    have hdeg : q.natDegree ≤ n := by
      rw [hq]
      calc ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).natDegree
          ≤ (Polynomial.hermite n).natDegree := Polynomial.natDegree_map_le
        _ = n := Polynomial.natDegree_hermite
    have hpow : ∀ i : ℕ, i ≤ n → |t| ^ i ≤ (1 + |t|) ^ n := by
      intro i hi
      calc |t| ^ i ≤ (1 + |t|) ^ i := pow_le_pow_left₀ (abs_nonneg t) (by linarith [abs_nonneg t]) i
        _ ≤ (1 + |t|) ^ n := pow_le_pow_right₀ (by linarith [abs_nonneg t]) hi
    calc |Polynomial.eval t q|
        = |∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * t ^ i| := by
            rw [Polynomial.eval_eq_sum_range]
      _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i * t ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * |t| ^ i := by
            apply Finset.sum_congr rfl; intro i _; rw [abs_mul, abs_pow]
      _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * (1 + |t|) ^ n := by
            apply Finset.sum_le_sum; intro i hi
            have hi' : i ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hdeg
            exact mul_le_mul_of_nonneg_left (hpow i hi') (abs_nonneg _)
      _ = (∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|) * (1 + |t|) ^ n := by
            rw [Finset.sum_mul]
      _ ≤ (∑ k ∈ Finset.range (n + 1),
              |(((Polynomial.hermite n).map (algebraMap ℤ ℝ)).coeff k)|) * (1 + |t|) ^ n := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by positivity) _)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_subset_range.mpr (by omega)
            · intro k _ _; exact abs_nonneg _

/-- The product indexed by `α` grows at most like `(1 + R)^(∑ i, α i)` when
all coordinates are bounded in absolute value by `R`. -/
lemma abs_prod_aeval_hermite_le {N : ℕ} (α : Fin N → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin N → ℝ) (R : ℝ), 0 ≤ R →
      (∀ i, |x i| ≤ R) →
      |∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))|
        ≤ C * (1 + R) ^ (∑ i, α i) := by
  choose M hM0 hM using abs_aeval_hermite_le
  refine ⟨∏ i, M (α i), ?_, ?_⟩
  · exact Finset.prod_nonneg (fun i _ => hM0 (α i))
  · intro x R hR hx
    rw [Finset.abs_prod]
    calc ∏ i, |Polynomial.aeval (x i) (Polynomial.hermite (α i))|
        ≤ ∏ i, (M (α i) * (1 + |x i|) ^ (α i)) := by
          apply Finset.prod_le_prod₀
          · intro i _; exact abs_nonneg _
          · intro i _; exact hM (α i) (x i)
      _ = (∏ i, M (α i)) * ∏ i, (1 + |x i|) ^ (α i) := Finset.prod_mul_distrib
      _ ≤ (∏ i, M (α i)) * ∏ i, (1 + R) ^ (α i) := by
          apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => hM0 (α i)))
          apply Finset.prod_le_prod₀
          · intro i _; positivity
          · intro i _
            exact pow_le_pow_left₀ (by positivity) (by linarith [hx i]) _
      _ = (∏ i, M (α i)) * (1 + R) ^ (∑ i, α i) := by
          rw [Finset.prod_pow_eq_pow_sum]

lemma iteratedDeriv_exp_neg_sq_eq (n : ℕ) :
    iteratedDeriv n (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
      = fun z => (-1 : ℝ) ^ n * (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).eval z)
          * Real.exp (-(z ^ 2 / 2)) := by
  funext z
  rw [iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
    aeval_hermite_eq_eval_map]

lemma integrable_iteratedDeriv_exp_neg_sq (n : ℕ) :
    Integrable (fun y : ℝ => iteratedDeriv n (fun z : ℝ => Real.exp (-(z ^ 2 / 2))) y) := by
  have hP := integrable_polynomial_mul_gaussian ((Polynomial.hermite n).map (algebraMap ℤ ℝ))
  have h2 : Integrable (fun y : ℝ => (-1 : ℝ) ^ n *
      (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).eval y) * Real.exp (-(y ^ 2 / 2))) :=
    (hP.const_mul ((-1 : ℝ) ^ n)).congr (Filter.Eventually.of_forall fun y => by ring)
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [iteratedDeriv_exp_neg_sq_eq]





end

end Commons.Analysis.GaussianMeasure
