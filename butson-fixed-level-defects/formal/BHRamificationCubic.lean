module

public import BHRamificationStatement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

public section

noncomputable section

namespace BHRamification

open scoped ComplexConjugate

variable {z : Quad} {u a b c : ℂ} {x : Triple}

/-- The determinant guard implies distinct root labels at the seed. -/
theorem labels_distinct (d : (side z x).det ≠ 0) : Function.Injective x := by
  intro i j e
  by_contra ne
  apply d
  apply Matrix.det_zero_of_column_eq ne
  intro k
  fin_cases k
  · rfl
  · exact e
  · exact congrArg (mate z) e

private theorem divided (ha : cubic z u a = 0) (hb : cubic z u b = 0) (ab : a ≠ b) :
    a^2 + a*b + b^2 - s z * (a + b) + u * conj (s z) = 0 := by
  apply (mul_eq_zero.mp (show (a - b) * _ = 0 from ?_)).resolve_left (sub_ne_zero.mpr ab)
  calc
    _ = cubic z u a - cubic z u b := by unfold cubic; ring
    _ = 0 := by rw [ha, hb, sub_zero]

private theorem factored (ha : cubic z u a = 0) (hb : cubic z u b = 0)
    (hc : cubic z u c = 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ y, cubic z u y = (y-a) * (y-b) * (y-c) := by
  have h1 := divided ha hb ab
  have h2 := divided ha hc ac
  have sum : a + b + c = s z := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (b - c) * _ = 0 from ?_)).resolve_left (sub_ne_zero.mpr bc)
    calc
      _ = (a^2 + a*b + b^2 - s z * (a+b) + u * conj (s z)) -
          (a^2 + a*c + c^2 - s z * (a+c) + u * conj (s z)) := by ring
      _ = 0 := by rw [h1, h2, sub_zero]
  have coef : u * conj (s z) = a*b + a*c + b*c := by
    calc
      _ = -(a^2 + a*b + b^2 - s z * (a+b)) := eq_neg_of_add_eq_zero_right h1
      _ = _ := by rw [← sum]; ring
  intro y
  calc
    _ = cubic z u y - cubic z u a := by rw [ha, sub_zero]
    _ = _ := by unfold cubic; rw [coef, ← sum]; ring

theorem root_product (h : Function.Injective x) (roots : ∀ j, cubic z u (x j) = 0) :
    x 0 * x 1 * x 2 = u := by
  have e := factored (roots 0) (roots 1) (roots 2)
    (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)) 0
  simpa [cubic] using e.symm

private theorem simple (ha : cubic z u a = 0) (hb : cubic z u b = 0)
    (hc : cubic z u c = 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ d : ℂ, HasDerivAt (cubic z u) d a ∧ d ≠ 0 := by
  rw [funext (factored ha hb hc ab ac bc)]
  have g := hasDerivAt_id' a
  have d := ((g.sub_const a).mul (g.sub_const b)).mul (g.sub_const c)
  exact ⟨_, d, by simpa using mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac)⟩

theorem simple_root (h : Function.Injective x) (roots : ∀ j, cubic z u (x j) = 0)
    (j : Fin 3) : ∃ d : ℂ, HasDerivAt (cubic z u) d (x j) ∧ d ≠ 0 := by
  have e (i j k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :=
    simple (roots i) (roots j) (roots k) (h.ne h1) (h.ne h2) (h.ne h3)
  fin_cases j
  · exact e 0 1 2 (by decide) (by decide) (by decide)
  · exact e 1 0 2 (by decide) (by decide) (by decide)
  · exact e 2 0 1 (by decide) (by decide) (by decide)

end BHRamification
end
