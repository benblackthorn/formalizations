module

public import ConductorDescent.Further.AtFortyFour.Masks.Signs
import Mathlib.Tactic.FinCases

/-!
# The sign rows of a correlation

In the cyclic case the last two rows come together. Shifting the
second vector by one interchanges these rows up to sign.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- The correlation sum at lag `d` in the chosen group law, shifting the second vector. -/
@[expose]
noncomputable def corr (k : Bool) (x y : I → E) (d : I) : E :=
  ∑ c, x c * y (plus k c d)

theorem three_zero : (3 : E) = 0 := by
  simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero E 3

theorem row_twice (x : I → E) (c : I) : row (row x) c = x c := by
  have h : row (row x) c = x c + 3 * x c := by
    fin_cases c <;> simp only [Fin.isValue, row] <;> ring!
  rw [h, three_zero, zero_mul, add_zero]

theorem row_zero {x : I → E} (h : ∀ i, row x i = 0) : x = 0 := by
  funext c
  rw [← row_twice x c, funext h]
  fin_cases c <;> simp [row]

theorem real_row (k : Bool) (x y : I → E) (i : I)
    (h : k = false ∨ i.val < 2) : row (corr k x y) i = row x i * row y i := by
  have r (d : I) : corr k x y d =
      x 0 * y (plus k 0 d) + x 1 * y (plus k 1 d) +
      x 2 * y (plus k 2 d) + x 3 * y (plus k 3 d) := Fin.sum_univ_four _
  cases k <;> fin_cases i <;> try (exfalso; revert h; decide)
  all_goals
    simp only [Fin.isValue, row, r]
    ring!

theorem singular_real {k : Bool} {x y : I → E} {i : I}
    (zero : corr k x y = 0) (hit : row x i ≠ 0)
    (unique : ∀ t, row y t = 0 → t = i) : k = false ∨ i.val < 2 := by
  cases k
  · exact Or.inl rfl
  let z : I → E := fun t => y (t+1)
  have alt (d : I) : ∑ c, x c * z (plus true c d) = 0 := by
    change ∑ c, x c * y (c+d+1) = 0
    simp_rw [add_assoc]
    exact congrFun zero (d+1)
  have e := (mul_eq_zero.mp (sign_product true alt i)).resolve_left hit
  fin_cases i
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · have eq : row z 2 = -row y 3 := by
      change y 1 + y 2 - y 3 - y 0 = -(y 0 - y 1 - y 2 + y 3)
      ring
    exact ((by decide : (3 : I) ≠ 2) (unique 3 (neg_eq_zero.mp (eq.symm.trans e)))).elim
  have eq : row z 3 = row y 2 := by
    change y 1 - y 2 - y 3 + y 0 = y 0 + y 1 - y 2 - y 3
    ring
  exact ((by decide : (2 : I) ≠ 3) (unique 2 (eq.symm.trans e))).elim

end ConductorDescent.FortyFour
