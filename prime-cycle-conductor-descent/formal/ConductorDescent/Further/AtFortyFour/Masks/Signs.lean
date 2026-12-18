module

public import ConductorDescent.Further.AtFortyFour.Masks.Extension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Four sign rows for both groups of order four

In the cyclic case the two remaining equations express orthogonality
and proportionality of two pairs. Anisotropy forces one pair to be zero.
-/

public section

namespace ConductorDescent.FortyFour

/-- The four fibre indices, with their group law chosen separately. -/
abbrev I := Fin 4

/-- True selects the cyclic group, false the Klein group. -/
@[expose]
def plus (cyclic : Bool) (c d : I) : I :=
  if cyclic then c + d else c ^^^ d

/-- The indicated signed sum of the four entries, using the four Walsh sign rows. -/
@[expose]
def row {R : Type*} [AddCommGroup R] (x : I → R) (i : I) : R :=
  match i with
  | 0 => x 0 + x 1 + x 2 + x 3
  | 1 => x 0 - x 1 + x 2 - x 3
  | 2 => x 0 + x 1 - x 2 - x 3
  | 3 => x 0 - x 1 - x 2 + x 3

private theorem eliminate {a b c d : E} (dot : a*c + b*d = 0) (det : a*d - b*c = 0) :
    (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by
  by_cases h : a^2 + b^2 = 0
  · exact Or.inl (anisotropic h)
  right
  constructor
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    linear_combination a * dot - b * det
  apply mul_left_cancel₀ h
  rw [mul_zero]
  linear_combination b * dot + a * det

variable {x y : I → E}

private theorem klein (h : ∀ d, ∑ c, x c * y (plus false c d) = 0)
    (i : I) : row x i * row y i = 0 := by
  have a : x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 = 0 := by
    simpa only [Fin.sum_univ_four] using! h 0
  have b : x 0*y 1 + x 1*y 0 + x 2*y 3 + x 3*y 2 = 0 := by
    simpa only [Fin.sum_univ_four] using! h 1
  have c : x 0*y 2 + x 1*y 3 + x 2*y 0 + x 3*y 1 = 0 := by
    simpa only [Fin.sum_univ_four] using! h 2
  have d : x 0*y 3 + x 1*y 2 + x 2*y 1 + x 3*y 0 = 0 := by
    simpa only [Fin.sum_univ_four] using! h 3
  fin_cases i <;> simp only [Fin.isValue, row]
  · linear_combination a + b + c + d
  · linear_combination a - b + c - d
  · linear_combination a + b - c - d
  linear_combination a - b - c + d

private theorem cyclic (h : ∀ d, ∑ c, x c * y (plus true c d) = 0)
    (i : I) : row x i * row y i = 0 := by
  have a : x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 = 0 := by
    simpa only [Fin.sum_univ_four] using! h 0
  have b : x 0*y 1 + x 1*y 2 + x 2*y 3 + x 3*y 0 = 0 := by
    simpa only [Fin.sum_univ_four] using! h 1
  have c : x 0*y 2 + x 1*y 3 + x 2*y 0 + x 3*y 1 = 0 := by
    simpa only [Fin.sum_univ_four] using! h 2
  have d : x 0*y 3 + x 1*y 0 + x 2*y 1 + x 3*y 2 = 0 := by
    simpa only [Fin.sum_univ_four] using! h 3
  have dot : (x 0-x 2)*(y 0-y 2) + (x 1-x 3)*(y 1-y 3) = 0 := by
    linear_combination a - c
  have det : (x 0-x 2)*(y 1-y 3) - (x 1-x 3)*(y 0-y 2) = 0 := by
    linear_combination b - d
  fin_cases i <;> simp only [Fin.isValue, row]
  · linear_combination a + b + c + d
  · linear_combination a - b + c - d
  · rcases eliminate dot det with ⟨e,f⟩ | ⟨e,f⟩
    · apply mul_eq_zero_of_left
      linear_combination e + f
    apply mul_eq_zero_of_right
    linear_combination e + f
  rcases eliminate dot det with ⟨e,f⟩ | ⟨e,f⟩
  · apply mul_eq_zero_of_left
    linear_combination e - f
  apply mul_eq_zero_of_right
  linear_combination e - f

theorem sign_product (k : Bool) (h : ∀ d, ∑ c, x c * y (plus k c d) = 0)
    (i : I) : row x i * row y i = 0 := by
  cases k
  · exact klein h i
  exact cyclic h i

end ConductorDescent.FortyFour
