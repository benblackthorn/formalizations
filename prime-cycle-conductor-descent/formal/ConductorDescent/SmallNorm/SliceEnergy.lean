module

public import ConductorDescent.SmallNorm.PrimeSlices
import ConductorDescent.Interval.PrimeCounts

/-!
# Two second moments for the slices

Orthogonality sums over every frequency, including zero. Subtract the squared
modulus at zero. The remaining sum is half the sum of squared differences
over ordered pairs of coefficients.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {r : ℕ} {β : ℂ}

private theorem orthogonal (hr : 0 < r) (hβ : IsPrimitiveRoot β r) (i j : Fin r) :
    (∑ t ∈ range r, (β ^ i.val * star (β ^ j.val)) ^ t) =
      if i = j then (r : ℂ) else 0 := by
  have h (u : Fin r) : IsLetter r (β ^ u.val) := letter_pow hβ.pow_eq_one
  have eq : β ^ i.val * star (β ^ j.val) = 1 ↔ i = j := by
    rw [star_eq_inv hr.ne' (h j), ← div_eq_mul_inv, div_eq_one_iff_eq (letter_ne_zero hr.ne' (h j))]
    exact ⟨fun e => Fin.ext (hβ.pow_inj i.isLt j.isLt e), fun e => by rw [e]⟩
  simp only [Interval.letter_sum (letter_product_star (h i) (h j)), eq]

private theorem all_frequencies (hr : 0 < r) (hβ : IsPrimitiveRoot β r) (c : Fin r → ℂ) :
    (∑ t ∈ range r, wave c (β ^ t) * star (wave c (β ^ t))) =
      r * ∑ i, c i * star (c i) := by
  have expansion (t : ℕ) :
      wave c (β ^ t) * star (wave c (β ^ t)) =
        ∑ i, ∑ j, c i * star (c j) * (β ^ i.val * star (β ^ j.val)) ^ t := by
    rw [wave, star_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_pow, ← star_pow, pow_right_comm β i.val t, pow_right_comm β j.val t,
      star_mul', mul_mul_mul_comm]
  simp_rw [expansion]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← mul_sum, orthogonal hr hβ, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact mul_comm _ _

/-- If every frequency has squared modulus two, the coefficient energies sum to two. -/
theorem repeated_energy (hr : 0 < r) (hβ : IsPrimitiveRoot β r) {c : Fin r → ℂ}
    (two : ∀ t, wave c (β ^ t) * star (wave c (β ^ t)) = 2) :
    ∑ i, c i * star (c i) = 2 := by
  have eq := all_frequencies hr hβ c
  simp only [two, sum_const, card_range, nsmul_eq_mul] at eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne') eq.symm

/-- The pairwise sum is twice the difference of the two moments. -/
theorem coefficient_variance (c : Fin r → ℂ) :
    (∑ i, ∑ j, (c i - c j) * star (c i - c j)) =
      2 * (r * (∑ i, c i * star (c i)) - wave c 1 * star (wave c 1)) := by
  have eq (i j) : (c i - c j) * star (c i - c j) =
      c i * star (c i) + c j * star (c j) - c i * star (c j) - c j * star (c i) := by
    rw [star_sub]
    ring
  simp only [eq, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, wave, one_pow, mul_one, star_sum, ← mul_sum, ← sum_mul]
  ring

/-- For a prime occurring once, the other frequencies control pairwise differences. -/
theorem simple_energy (hr : 0 < r) (hβ : IsPrimitiveRoot β r) {c : Fin r → ℂ}
    (two : ∀ t, 0 < t → t < r → wave c (β ^ t) * star (wave c (β ^ t)) = 2) :
    (∑ i, ∑ j, (c i - c j) * star (c i - c j)) = ((4 * (r - 1) : ℕ) : ℂ) := by
  let e := fun t : ℕ => wave c (β ^ t) * star (wave c (β ^ t))
  have eq : (∑ t ∈ range r, e t) = ((r - 1 : ℕ) : ℂ) * 2 + e 0 := by
    have h := sum_range_succ' e (r - 1)
    rw [Nat.sub_add_cancel hr] at h
    rw [h, sum_congr rfl (show ∀ i ∈ range (r - 1), e (i + 1) = 2 from
      fun i hi => two _ (Nat.succ_pos i) (by have := mem_range.mp hi; omega))]
    rw [sum_const, card_range, nsmul_eq_mul]
  simp only [e, pow_zero] at eq
  rw [coefficient_variance, ← all_frequencies hr hβ, eq, add_sub_cancel_right, Nat.cast_mul]
  norm_num
  ring

end ConductorDescent.SmallNorm
