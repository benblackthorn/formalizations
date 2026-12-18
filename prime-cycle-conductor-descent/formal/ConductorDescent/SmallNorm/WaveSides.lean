module

public import ConductorDescent.SmallNorm.WaveGroup
import ConductorDescent.SmallNorm.EvenWaves

/-!
# Vanishing on both cosets

If every outer element is an involution, the outer coefficients
are zero or one and strict positivity at the sign forces their
sum below one. In the cyclic case the four-vector tests determine
all coefficients.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Finset

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G]
  {A B L : G → ℂ} {g t : G} {s : G → Bool}

private theorem all_zero (r : Coordinates s g t) (one : L 1 = 0)
    (a : L g = 0) (b : L (g ^ 2) = 0) (c : L (g ^ 3) = 0) (d : L (g ^ 4) = 0)
    (e : L t = 0) (f : L (g * t) = 0) (j : L (g ^ 2 * t) = 0)
    (m : L (g ^ 3 * t) = 0) (p : L (g ^ 4 * t) = 0) (x : G) : L x = 0 := by
  have zero : ∑ y, ((‖L y‖ : ℝ) : ℂ) = 0 := by
    rw [r.sum]
    simp [one, a, b, c, d, e, f, j, m, p]
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at zero
  exact norm_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp zero x
    (mem_univ _))

private theorem outer_zero (h : Source k q A B L) (sides : Sides s)
    (outer : ∀ y, s y ≠ true → y⁻¹ = y) {x : G} (out : s x ≠ true) : L x = 0 := by
  have sign := h.sign sides
  let W (y : G) := if s y then (0 : ℂ) else L y
  have form (y : G) : color s y * L y = L y - 2 * W y := by
    simp only [color, W]
    split <;> ring
  simp only [form, sum_sub_distrib, ← mul_sum, h.total, zero_sub, Complex.neg_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum] at sign
  have nonneg (y : G) : 0 ≤ (W y).re := by
    by_cases a : s y = true
    · simp [W, a]
    rcases h.fixed (outer y a) with e | e <;> simp [W, a, e]
  have le := single_le_sum (f := fun y => (W y).re) (fun y _ => nonneg y) (mem_univ x)
  rcases h.fixed (outer x out) with e | e
  · exact e
  have eq : (W x).re = 1 := by simp [W, out, e]
  linarith

private theorem third (r : Coordinates s g t) : g ^ 3 = (g ^ 2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, show 3 + 2 = 5 from rfl, ← r.five, pow_orderOf_eq_one]

private theorem fourth (r : Coordinates s g t) : g ^ 4 = g⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show 4 + 1 = 5 from rfl, ← r.five, pow_orderOf_eq_one]

private theorem split_case (h : Source k q A B L) (r : Coordinates s g t)
    (outer : ∀ y, s y ≠ true → y⁻¹ = y) (x : G) : L x = 0 := by
  have away := fun {y : G} (out : s y ≠ true) => outer_zero h r.sides outer out
  have first := away r.outside
  have next : L (g * t) = 0 := away (by simpa using r.outer 1)
  have tail (n : ℕ) := away (r.outer n)
  have sum := h.total
  rw [r.sum, first, next, tail, tail, tail, h.zero, third r, fourth r,
    h.inverse, h.inverse] at sum
  obtain ⟨a, b⟩ := two_terms h.odd h.least (h.term g) (h.term (g ^ 2))
    (by linear_combination sum)
  apply all_zero r h.zero a b _ _ first next (tail 2) (tail 3) (tail 4) x
  · rw [third r, h.inverse, b, star_zero]
  rw [fourth r, h.inverse, a, star_zero]

private theorem cyclic_case (h : Source k q A B L) (r : Coordinates s g t)
    (step : Step g t) (x : G) : L x = 0 := by
  have a : L (g ^ 3) = star (L (g ^ 2)) := by rw [third r, h.inverse]
  have b : L (g ^ 4) = star (L g) := by rw [fourth r, h.inverse]
  have c : L (g ^ 3 * t) = star (L (g ^ 2 * t)) := by
    rw [third r, step.square.reverse, h.inverse]
  have d : L (g ^ 4 * t) = star (L (g * t)) := by rw [fourth r, step.reverse, h.inverse]
  have sum := h.total
  rw [r.sum, h.zero, a, b, c, d] at sum
  rcases h.fixed step.inv with z | active
  · have second := h.tests step.square z
    rw [step.fourth, step.reverse, h.inverse, h.inverse] at second
    rw [z] at sum
    obtain ⟨i, j, m, p⟩ := even_waves h.odd h.least (h.term g) (h.term (g * t))
      (h.term (g ^ 2)) (h.term (g ^ 2 * t)) (by linear_combination sum)
      (h.tests step z) second
    apply all_zero r h.zero i m _ _ z j p _ _ x <;> simp only [a, b, c, d, i, j, m, p, star_zero]
  have second := h.sharp step.square active
  rw [step.fourth, step.reverse, h.inverse, h.inverse] at second
  rw [active] at sum
  exfalso
  apply odd_waves h.odd (h.term g) (h.term (g * t)) (h.term (g ^ 2)) (h.term (g ^ 2 * t))
    (by linear_combination sum) _ (h.sharp step active) second
  intro eq
  rw [star_sub, star_sub] at eq
  have sign := h.sign r.sides
  have outside : s (g * t) ≠ true := by simpa using r.outer 1
  have value : (∑ y, color s y * L y) = -2 := by
    rw [r.sum]
    simp only [color, h.zero, r.sides.one, r.inside, r.inner, r.outside, outside, r.outer,
      Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul, a, b, c, d, active]
    linear_combination eq
  rw [value, Complex.neg_re, Complex.re_ofNat] at sign
  linarith

theorem Source.vanish (h : Source k q A B L) (x : G) : L x = 0 := by
  obtain ⟨s, sides⟩ := partition h.size
  obtain ⟨g, t, r⟩ := coordinates h.size sides
  rcases r.directions with step | involutions
  · exact cyclic_case h r step x
  exact split_case h r involutions x

end ConductorDescent.SmallNorm.Time.Ten.Wave
