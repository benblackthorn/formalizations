module

public import ConductorDescent.Applications.ArcShift

/-!
# The isolated-digit condition after normalization

A common rotation permutes the pairs of opposite digits.
An independent shift of one row leaves its inventory or
replaces it by the reflection. Neither operation changes
the isolated-digit condition.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem shifted_stock (F : Row) (u t : Bool) (d : Digit 5) :
    stock (shift u t F) d = stock F (if u then -d else d) := by
  rw [shift, stock_roll]
  cases u
  · rfl
  simp only [ite_true, parity_mirror]
  change stock F ((2 : Digit 5)^10*d) = stock F (-d)
  rw [show (2 : Digit 5)^10 = -1 by decide, neg_one_mul]

variable {F G : Row}

theorem thick_shift (h : Thick (stock F) (stock G)) (u t v w : Bool) :
    Thick (stock (shift u t F)) (stock (shift v w G)) := by
  intro d hd
  have hh := h d hd
  simp only [shifted_stock, neg_neg]
  cases u <;> cases v <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem thick_spin (h : Thick (stock F) (stock G)) (a : ℕ) :
    Thick (stock (spin a F)) (stock (spin a G)) := by
  intro d hd
  have hn : 5*(2^a*d) ≠ 0 := by
    rw [mul_left_comm]
    intro he
    apply hd
    apply (unit a).injective
    change 2^a*(5*d) = 2^a*0
    rw [mul_zero, he]
  change stock F (2^a*d) + stock G (2^a*d) + (stock F (2^a*(-d)) + stock G (2^a*(-d))) ≠ 1
  rw [mul_neg]
  exact h _ hn

end ConductorDescent.Pentagon.Parity
