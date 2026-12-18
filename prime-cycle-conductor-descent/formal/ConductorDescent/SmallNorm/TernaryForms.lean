module

public import ConductorDescent.SmallNorm.TernaryMeasurements

/-!
# Weights for the other cosets of the fifteenth roots

In the field with seven elements the three cubic roots are 1, 2
and 4. Use these as coefficients on each cubic class. Combine five
such classes with coefficients of sum zero. Uniformity of the
corrected lists then makes the weighted sums opposite, at every
choice of the reference phase.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {q z w : ℂ}

/-- One coefficient for each of the five translates. -/
abbrev Mask := Fin 5 → ZMod 7

/-- Corrected multiplicities at three cubic translates with weights 1, 2 and 4. -/
@[expose]
noncomputable def cubicForm (A : G → ℂ) (t : G) (q w : ℂ) :=
  ∑ b : Fin 3, (2 : ZMod 7) ^ b.val * marked A t (q * w ^ b.val)

/-- Linear combination of the five cubic sums with the supplied weights. -/
@[expose]
noncomputable def form (A : G → ℂ) (t : G) (q z w : ℂ) (m : Mask) :=
  ∑ a : Fin 5, m a * cubicForm A t (q * z ^ a.val) w

theorem cubic_expansion (A : G → ℂ) (t : G) (q w : ℂ) :
    cubicForm A t q w = -2 * difference A t q w - 4 * difference A t q (w ^ 2) := by
  rw [cubicForm, Fin.sum_univ_three]
  change 2 ^ 0 * marked A t (q * w ^ 0) + 2 ^ 1 * marked A t (q * w ^ 1) +
      2 ^ 2 * marked A t (q * w ^ 2) = _
  have h : (7 : ZMod 7) = 0 := by decide
  simp only [pow_zero, pow_one, mul_one, difference]
  linear_combination marked A t q * h

theorem cubic_shift (u : Uniform A B) {t : G} (ne : t ≠ 1) (q : ℂ)
    (hz : z ∈ roots 5) (hw : w ∈ roots 3) :
    cubicForm A t (q * z) w + cubicForm B t (q * z) w =
      cubicForm A t q w + cubicForm B t q w := by
  simp only [cubic_expansion, mul_comm q z]
  linear_combination 2 * difference_shift u ne q hz hw +
    4 * difference_shift u ne q hz (letter_pow (j := 2) hw)

theorem form_sum (u : Uniform A B) {t : G} (ne : t ≠ 1) (q : ℂ)
    (hz : z ∈ roots 5) (hw : w ∈ roots 3) {m : Mask} (zero : ∑ i, m i = 0) :
    form A t q z w m + form B t q z w m = 0 := by
  rw [form, form, ← sum_add_distrib]
  simp only [← mul_add, cubic_shift u ne q (letter_pow hz) hw, ← sum_mul, zero, zero_mul]

theorem form_star (A : G → ℂ) (t : G) (q z w : ℂ) (m : Mask) :
    form A t⁻¹ (star q) (star z) (star w) m = form A t q z w m := by
  simp only [form, cubicForm, ← star_pow, ← star_mul', marked_star]

/-- The weight attached to one occurrence of a product. -/
@[expose]
noncomputable def evaluateAt (q z w : ℂ) (m : Mask) (v : ℂ) :=
  ∑ a : Fin 5, m a * ∑ b : Fin 3,
    (2 : ZMod 7) ^ b.val * if v = q * z ^ a.val * w ^ b.val then 1 else 0

private theorem power_phase (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (q : ℂ) (a b : ℕ) : (q * z ^ a * w ^ b) ^ 15 = q ^ 15 := by
  rw [mul_pow, mul_pow, letter_of_dvd (by decide : 5 ∣ 15) (letter_pow hz.pow_eq_one),
    letter_of_dvd (by decide : 3 ∣ 15) (letter_pow hw.pow_eq_one), mul_one, mul_one]

theorem evaluate_miss (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3) (m : Mask)
    {v : ℂ} (ne : v ^ 15 ≠ q ^ 15) : evaluateAt q z w m v = 0 := by
  have diff (a b : ℕ) : v ≠ q * z ^ a * w ^ b := by
    rintro rfl
    exact ne (power_phase hz hw _ _ _)
  simp [evaluateAt, diff]

theorem phase_inj (hq : q ≠ 0) (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    {i a : Fin 5} {j b : Fin 3} :
    q * z ^ i.val * w ^ j.val = q * z ^ a.val * w ^ b.val ↔ i = a ∧ j = b := by
  rw [mul_assoc, mul_assoc, mul_right_inj' hq]
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have proj (x y : ℕ) : (z ^ x * w ^ y) ^ 6 = z ^ x := by
    rw [mul_pow, letter_of_dvd (by decide : 3 ∣ 6) (letter_pow hw.pow_eq_one), mul_one,
      pow_right_comm z, show 6 = 5 + 1 from rfl, pow_succ, hz.pow_eq_one, one_mul]
  have eq := congrArg (fun x : ℂ => x ^ (6 : ℕ)) h
  rw [proj, proj] at eq
  have first := Fin.ext (hz.pow_inj i.isLt a.isLt eq)
  rw [eq] at h
  exact ⟨first, Fin.ext (hw.pow_inj j.isLt b.isLt
    (mul_left_cancel₀ (pow_ne_zero _ (hz.ne_zero (by decide))) h))⟩

theorem evaluate_hit (hq : q ≠ 0) (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (m : Mask) (a : Fin 5) (b : Fin 3) :
    evaluateAt q z w m (q * z ^ a.val * w ^ b.val) = m a * 2 ^ b.val := by
  rw [evaluateAt, sum_eq_single a]
  · simp [phase_inj hq hz hw]
  · intro i _ ne
    simp [phase_inj hq hz hw, ne.symm]
  simp

theorem form_clock (A : G → ℂ) {e : Fin 11 ≃ G} (c : Clock e) (x : G) (t : Fin 11)
    (far : q ^ 15 ≠ 1) (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3) (m : Mask) :
    form A (e t) q z w m = ∑ i, evaluateAt q z w m
      (fromSite e x A i * star (fromSite e x A (i + t))) := by
  have diff (a b : ℕ) : 1 ≠ q * z ^ a * w ^ b := by
    intro eq
    exact far (by rw [← power_phase hz hw q a b, ← eq, one_pow])
  simp only [form, cubicForm, marked, ite_eq_right (diff _ _), zero_add, c.count x A,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, evaluateAt]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum, sum_comm (s := (univ : Finset (Fin 11)))]
  simp only [mul_sum]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
