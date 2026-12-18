module

public import ConductorDescent.Applications.DigitScore

/-!
# A column of elimination

Choose the last row with a nonzero coefficient in this
column and scale it to a leading one. A column without a
pivot uses the zero row. Subtracting the chosen multiples
from every row clears the column in either case.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Choose one row separately at each position. -/
@[expose]
def chosen (w n : ℕ) (M : ℕ → Lanes) (j : ℕ) : ℕ → Lanes
  | 0 => blank
  | i + 1 => select (repeatBits w n ((get w j (M i)).nz)) (M i) (chosen w n M j i)

/-- Scale the chosen row by the inverse of its leading coefficient. -/
@[expose]
def normal (w n m : ℕ) (M : ℕ → Lanes) (j : ℕ) : Lanes :=
  let c := chosen w n M j m
  times (broadcast w n (reciprocal (get w j c))) c

/-- Clear the first k columns. -/
@[expose]
def clear (w n m : ℕ) (M : ℕ → Lanes) : ℕ → ℕ → Lanes
  | 0, i => M i
  | j + 1, i =>
    let A := clear w n m M j
    diff (A i) (times (broadcast w n (get w j (A i))) (normal w n m A j))

/-- Pivot for the j-th column, zero in a free column. -/
@[expose]
def pivot (w n m : ℕ) (M : ℕ → Lanes) (j : ℕ) : Lanes :=
  normal w n m (clear w n m M j) j

variable {w p n m j l : ℕ} {M : ℕ → Lanes} {x : Word}

theorem chosen_coeff (hp : p < w) (hl : l < n) :
    coeff w p l (chosen w n M j (m + 1)) =
      if coeff w p j (M m) ≠ 0 then coeff w p l (M m) else coeff w p l (chosen w n M j m) := by
  simp only [chosen, coeff, at_select, repeat_bit hp hl, at_nonzero, at_get]
  rfl

theorem normal_coeff (hp : p < w) (hl : l < n) :
    coeff w p l (normal w n m M j) =
      (coeff w p j (chosen w n M j m))⁻¹ * coeff w p l (chosen w n M j m) := by
  rw [normal, coeff, at_times]
  have he := coeff_broadcast hp hl (reciprocal (get w j (chosen w n M j m)))
  unfold coeff at he
  rw [he, at_reciprocal, at_get]
  rfl

theorem Satisfies.chosen (h : Satisfies w p n m M x) (hp : p < w) (j : ℕ) :
    score w p n (DigitCheck.chosen w n M j m) x = 0 := by
  induction m with
  | zero => rw [DigitCheck.chosen, score_blank]
  | succ m ih =>
    rw [DigitCheck.chosen, score_select hp]
    split
    · exact h _ (Nat.lt_succ_self _)
    exact ih (fun i hi => h i (by omega))

theorem Satisfies.normal (h : Satisfies w p n m M x) (hp : p < w) (j : ℕ) :
    score w p n (DigitCheck.normal w n m M j) x = 0 := by
  rw [DigitCheck.normal, score_times hp, h.chosen hp, mul_zero]

theorem Satisfies.clear (h : Satisfies w p n m M x) (hp : p < w) (k : ℕ) :
    Satisfies w p n m (DigitCheck.clear w n m M k) x := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i hi
    rw [DigitCheck.clear, score_diff, score_times hp, ih.normal hp, ih i hi, mul_zero, sub_zero]

end ConductorDescent.DigitCheck
