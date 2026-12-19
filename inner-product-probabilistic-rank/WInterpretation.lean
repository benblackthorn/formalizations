module

public import WalshRank
import WSign

/-! # Agreement, rescaling and the gap inside the quarter circle -/

public section
noncomputable section
open Classical

namespace WalshRank

/-- The agreement rate of a sign table with the Walsh matrix is `(1 + corr f) / 2`. -/
theorem agreement_fraction : Agreement := by
  intro n f hf
  unfold hitRate corr
  have hpoint : ∀ x y : Word n,
      2 * (if f x y = walsh x y then (1 : ℝ) else 0) = 1 + walsh x y * f x y := by
    intro x y
    rcases hf x y with hf1 | hf1 <;> rcases walsh_sign x y with hw1 | hw1 <;>
      simp only [hf1, hw1] <;> norm_num
  have hsum :
      2 * (∑ x : Word n, ∑ y : Word n, if f x y = walsh x y then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (2 * n) + ∑ x : Word n, ∑ y : Word n, walsh x y * f x y := by
    simp_rw [Finset.mul_sum, hpoint, Finset.sum_add_distrib, sum_one_words]
  have hsum' :
      (∑ x : Word n, ∑ y : Word n, if f x y = walsh x y then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ (2 * n) + ∑ x : Word n, ∑ y : Word n, walsh x y * f x y) / 2 := by
    linarith only [hsum]
  rw [hsum']
  have hden : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) two_ne_zero
  rw [div_right_comm, add_div, div_self hden]

/-- For every `δ > 0`, scaling the Walsh matrix by `1 - δ` changes every entry and has squared
Frobenius error `δ ^ 2 * 2 ^ (2 * n)`. -/
theorem nearby_table : Nearby := by
  intro n δ hδ
  dsimp only
  have hdiff : ∀ x y : Word n,
      ((((1 - δ : ℝ) : ℂ) • walshMatrix n) - walshMatrix n) x y =
        ((-δ * walsh x y : ℝ) : ℂ) := by
    intro x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, walshMatrix, Matrix.of_apply,
      smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · intro x y hEq
    have hzero : ((((1 - δ : ℝ) : ℂ) • walshMatrix n) - walshMatrix n) x y = 0 := by
      simp only [Matrix.sub_apply, hEq, sub_self]
    rw [hdiff x y, Complex.ofReal_eq_zero, mul_eq_zero, neg_eq_zero] at hzero
    rcases hzero with hδ0 | hw0
    · exact hδ.ne' hδ0
    · have habs := abs_walsh x y
      rw [hw0, abs_zero] at habs
      exact zero_ne_one habs
  · unfold energy
    have hterm : ∀ x y : Word n,
        ‖((((1 - δ : ℝ) : ℂ) • walshMatrix n) - walshMatrix n) x y‖ ^ 2 = δ ^ 2 * 1 := by
      intro x y
      rw [hdiff x y, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_walsh,
        mul_one, sq_abs, mul_one]
    simp_rw [hterm, ← Finset.mul_sum, sum_one_words]

/-- For nonnegative rank and edit exponents strictly inside the unit circle, the decay constant
is strictly positive. -/
theorem positive_margin : PositiveMargin := by
  intro p q hp hq hpq
  have hq' : q < Real.sqrt (1 - p ^ 2) :=
    (Real.lt_sqrt hq).2 (lt_sub_iff_add_lt'.2 hpq)
  have hp' : p < Real.sqrt (1 - q ^ 2) :=
    (Real.lt_sqrt hp).2 (lt_sub_iff_add_lt.2 hpq)
  have hu := Real.sq_sqrt (show 0 ≤ 1 - p ^ 2 by linarith only [hpq, sq_nonneg q])
  have hv := Real.sq_sqrt (show 0 ≤ 1 - q ^ 2 by linarith only [hpq, sq_nonneg p])
  apply div_pos _ (by positivity)
  nlinarith only [hu, hv, sq_pos_of_pos (sub_pos.mpr hq'), sq_pos_of_pos (sub_pos.mpr hp')]

end WalshRank
