module

public import Cyc22TwelveOrdinaryWeight

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

namespace Palette

/-- Two vertical, two horizontal, two diagonal, and the two exceptional
    lines through the sole triple fibre. -/
@[expose] def coeffA (j : Fin 8) : ℤ :=
  if j = 2 ∨ j = 3 then 0 else if j = 6 then 2 else 1

/-- Coefficient of the second coordinate in a palette line equation. -/
@[expose] def coeffB (j : Fin 8) : ℤ :=
  if j = 0 ∨ j = 1 then 0 else if j = 4 then -1 else if j = 7 then 2 else 1

/-- Constant on the right of a palette line equation. -/
@[expose] def intercept (j : Fin 8) : ℤ :=
  if j = 4 ∨ j = 5 then 0 else if j = 1 ∨ j = 3 ∨ j = 6 then -1 else 1

/-- Incidence of a palette point with a listed line. -/
abbrev hit (j : Fin 8) (i : Fin 6) : Prop :=
  coeffA j * left i + coeffB j * right i = intercept j

/-- Vanishing determinant for three collinear palette points. -/
abbrev aligned (i j k : Fin 6) : Prop :=
  (left j - left i) * (right k - right i) =
    (left k - left i) * (right j - right i)

theorem nontrivial : ∀ l : Fin 8, coeffA l ≠ 0 ∨ coeffB l ≠ 0 := by decide

/-- Only the six signed colours are checked here, not their site preimages.
    Every line outside the eight displayed lines carries at most three labels. -/
theorem collinear (i j : Fin 6) :
    i ≠ j →
      (∃ l : Fin 8, ∀ k : Fin 6, aligned i j k → hit l k) ∨
      (weight i + weight j ≤ 3 ∧ ∀ k : Fin 6, aligned i j k → k = i ∨ k = j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem independent (l r : Fin 8) :
    l ≠ r → ∀ i j : Fin 6, hit l i → hit r i → hit l j → hit r j → i = j := by
  fin_cases l <;> fin_cases r <;> decide

theorem sizes (l : Fin 8) :
    (∑ i : Fin 6, if hit l i then weight i else 0) =
      if l = 4 ∨ l = 6 ∨ l = 7 then 4 else 5 := by
  rw [sum6]
  fin_cases l <;> decide

end Palette

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
