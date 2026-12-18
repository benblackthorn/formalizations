module

public import ConductorDescent.Applications.DigitOffered

/-!
# Introducing seven more coordinates

In four systems on mask 324 the differences at opposite
times give a useful choice of parameters. Adding them as
variables preserves every original solution, directly from
the defining equations.
-/

public section

namespace ConductorDescent.DigitCheck

/-- A coordinate functional, the same at every position. -/
@[expose]
def axis (w r j : ℕ) : Lanes := if j = r then mark (mask w) else blank

/-- Identify coordinate 58+r with the difference at opposite times r+1 and 28−r. -/
@[expose]
def extra (w r j : ℕ) : Lanes :=
  diff (diff (axis w (r + 1) j) (axis w (28 - r) j)) (axis w (58 + r) j)

/-- Extend a physical solution by the seven differences. -/
@[expose]
def extend (x : Word) : Word :=
  fun i => if i < 58 then x i else x (i - 57) - x (86 - i)

/-- Extend the linear system by the new coordinates and their seven defining rows. -/
@[expose]
def augmented (B : Batch) (r : ℕ) : Lanes :=
  if r < 47 then splice (B.width * 58) (matrix B r) blank
  else collect B.width (extra B.width (r - 47)) 65

variable {w p r : ℕ} {B : Batch} {x : Word}

private theorem axis_value (hp : p < w) (hr : r < 65) (x : Word) :
    ∑ j ∈ Finset.range 65, (axis w r j).atBit p * x j = x r := by
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hr)]
  · rw [axis, ite_eq_left rfl, at_mark, mask_bit hp, ite_eq_left rfl, one_mul]
  intro i _ hi
  rw [axis, ite_eq_right hi, at_blank, zero_mul]

private theorem defining_row (hp : p < w) (hr : r < 7) (x : Word) :
    score w p 65 (collect w (extra w r) 65) (extend x) = 0 := by
  have he : score w p 65 (collect w (extra w r) 65) (extend x) =
      ∑ j ∈ Finset.range 65, (extra w r j).atBit p * extend x j :=
    Finset.sum_congr rfl fun j hj =>
      congrArg (· * extend x j) (coeff_collect hp (Finset.mem_range.mp hj) _)
  rw [he]
  simp only [extra, at_diff, sub_mul, Finset.sum_sub_distrib]
  rw [axis_value hp (by omega), axis_value hp (by omega), axis_value hp (by omega)]
  simp only [extend, ite_eq_left (show r + 1 < 58 by omega),
    ite_eq_left (show 28 - r < 58 by omega), ite_eq_right (show ¬58 + r < 58 by omega)]
  rw [show 58 + r - 57 = r + 1 by omega, show 86 - (58 + r) = 28 - r by omega, sub_self]

theorem Satisfies.extend (h : Satisfies B.width p 58 47 (matrix B) x) (hp : p < B.width) :
    Satisfies B.width p 65 54 (augmented B) (DigitCheck.extend x) := by
  intro r hr
  rw [augmented]
  split
  · rename_i hl
    rw [show 65 = 58 + 7 by decide, score_splice hp, score_blank, add_zero]
    rw [← h r hl]
    exact Finset.sum_congr rfl fun i hi =>
      congrArg (_ * ·) (ite_eq_left (Finset.mem_range.mp hi))
  exact defining_row hp (by omega) _

end ConductorDescent.DigitCheck
