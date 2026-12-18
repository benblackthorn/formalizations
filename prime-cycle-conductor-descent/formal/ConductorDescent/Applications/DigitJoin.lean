module

public import ConductorDescent.Applications.DigitBatch

/-!
# Evaluating equations on the concatenated digit words

The first and second half of the coefficient row act on the
corresponding physical rows in increasing time order.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- A row of fifty-eight coefficients in two parts. -/
@[expose]
def pair (w : ℕ) (a b : ℕ → Lanes) : Lanes :=
  collect w (fun j => if j < 29 then a j else b (j - 29)) 58

/-- Evaluate a row of twenty-nine packed coefficients. -/
@[expose]
def rowScore (p : ℕ) (a : ℕ → Lanes) (u : ResidueWord) : ZMod 5 :=
  ∑ i ∈ Finset.range 29, (a i).atBit p * u (time i)

variable {w p : ℕ} {u v : ResidueWord}

theorem score_pair (hp : p < w) (a b : ℕ → Lanes) :
    score w p 58 (pair w a b) (join u v) = rowScore p a u + rowScore p b v := by
  rw [score, show 58 = 29 + 29 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    rw [pair, coeff_collect hp (by omega), join, ite_eq_left h, ite_eq_left h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [pair, coeff_collect hp (by omega), join, ite_eq_right (by omega),
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem row_blank (p : ℕ) (u : ResidueWord) : rowScore p (fun _ => blank) u = 0 := by
  simp [rowScore, at_blank]

theorem join_zero (he : ∀ i < 58, join u v i = 0) : u = 0 ∧ v = 0 := by
  constructor
  · funext i
    have hi := i.toAdd.val_lt
    have hl := he i.toAdd.val (by omega)
    rw [join, ite_eq_left hi, time, ZMod.natCast_zmod_val] at hl
    exact hl
  funext i
  have hi := i.toAdd.val_lt
  have hl := he (29 + i.toAdd.val) (by omega)
  rw [join, ite_eq_right (by omega), Nat.add_sub_cancel_left, time, ZMod.natCast_zmod_val] at hl
  exact hl

end ConductorDescent.DigitCheck
