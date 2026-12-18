module

public import ConductorDescent.Applications.QuarterCoefficients

/-!
# Real and imaginary parts at four columns

At column lag zero the two parity differences contribute
independently. At column lag one they contribute the skew
part of a cross correlation. Reversal changes the sign of
the second linear functional.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

/-- Difference above the even time column. -/
@[expose]
def evenPart (F : Frame 5 4) := signal (m := 2) F 0

/-- Difference above the odd time column. -/
@[expose]
def oddPart (F : Frame 5 4) := signal (m := 2) F 1

/-- Real comparison value for a single row. -/
@[expose]
def realScore (F : Frame 5 4) :=
  scalar evenWeight (evenPart F) (evenPart F) + scalar evenWeight (oddPart F) (oddPart F)

/-- Imaginary comparison value for a single row. -/
@[expose]
def skewScore (F : Frame 5 4) := 2 * scalar oddWeight (evenPart F) (oddPart F)

theorem neg_right (w : ℕ → ℕ) (a b : Digit 5 → ℤ) :
    scalar w a (-b) = -scalar w a b := by
  simp [scalar, measure, Parity.corr, mul_neg, Finset.sum_neg_distrib]

theorem neg_left (w : ℕ → ℕ) (a b : Digit 5 → ℤ) :
    scalar w (-a) b = -scalar w a b := by
  simp [scalar, measure, Parity.corr, neg_mul, mul_neg, Finset.sum_neg_distrib]

private theorem reverse (a b : Digit 5 → ℤ) :
    scalar oddWeight a b = -scalar oddWeight b a := by
  unfold scalar measure
  rw [← Equiv.sum_comp (Equiv.neg (Digit 5)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  change tone oddWeight (-d) * ((Parity.corr a b (-d) : ℤ) : Value) = _
  rw [antisymmetric, Parity.corr_reverse, neg_neg, neg_mul]

private theorem skew (F : Frame 5 4) :
    measure oddWeight (fun d => charge F 1 d - charge F 3 d) = -skewScore F := by
  have he (d : Digit 5) : charge F 1 d - charge F 3 d =
      Parity.corr (evenPart F) (-oddPart F) d + Parity.corr (oddPart F) (evenPart F) d := by
    have hh := edge_diff (m := 2) F 1 d
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one,
      sub_self, show (0 : ZMod 4)-1 = 1+↑(2 : ℕ) by decide, flipped] at hh
    rw [charge, charge, show mark (1 : ZMod 4) = 0 by decide, show mark (3 : ZMod 4) = 0 by decide]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    exact hh
  have h : measure oddWeight (fun d => charge F 1 d - charge F 3 d) =
      scalar oddWeight (evenPart F) (-oddPart F) + scalar oddWeight (oddPart F) (evenPart F) := by
    simp only [scalar, measure, he, Int.cast_add, mul_add, Finset.sum_add_distrib]
  rw [h, neg_right, reverse (oddPart F), skewScore]
  ring

variable {F G : Frame 5 4}

theorem real_pair (h : Linked F G) : realScore F + realScore G = target := by
  have hh := combined (m := 2) even_balanced h
  rw [target_eq]
  simpa only [realScore, evenPart, oddPart, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, Nat.cast_one, zero_add] using hh

theorem skew_pair (h : Linked F G) : skewScore F + skewScore G = 0 := by
  have hh := joint odd_balanced h 1 3
  rw [skew, skew, ← neg_add, neg_eq_zero] at hh
  exact hh

end ConductorDescent.Pentagon.Quarter
