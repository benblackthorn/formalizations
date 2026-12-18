module

public import ConductorDescent.Applications.ArcShift

/-!
# Autocorrelation of the parity difference

The difference between the two projected charges is the
autocorrelation of the difference of the columns, with a
correction of twenty-five at digit zero.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- The integer correlation of two digit arrays. -/
@[expose]
def corr (a b : Digit 5 → ℤ) (d : Digit 5) := ∑ x, a x * b (x-d)

/-- The difference of the two charges. -/
@[expose]
def contrast (F : Row) (d : Digit 5) := charge F 0 d - charge F 1 d

/-- The even column minus the odd column. -/
@[expose]
def excess (F : Row) (d : Digit 5) := (F 0 d : ℤ) - F 1 d

theorem corr_reverse (a b : Digit 5 → ℤ) (d : Digit 5) : corr a b d = corr b a (-d) := by
  rw [corr, corr, ← Equiv.sum_comp (Equiv.subRight d) (fun x => b x * a (x - -d))]
  simp [mul_comm]

theorem contrast_eq (F : Row) (d : Digit 5) :
    contrast F d = corr (excess F) (excess F) d - 25*mark d := by
  have h₀ : edge F 0 d =
      (∑ x, F 0 x * F 0 (x-d)) + ∑ x, F 1 x * F 1 (x-d) := by
    rw [edge, Grid.cyclic_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have h₁ : edge F 1 d =
      (∑ x, F 0 x * F 1 (x-d)) + ∑ x, F 1 x * F 0 (x-d) := by
    rw [edge, Grid.cyclic_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp [show (-1 : ZMod 2) = 1 by decide]
  have he : (edge F 0 d : ℤ) - edge F 1 d = corr (excess F) (excess F) d := by
    rw [h₀, h₁, corr]
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold excess; ring
  rw [contrast, charge, charge, ← he]
  rw [show mark (0 : ZMod 2) = 1 by simp [mark],
    show mark (1 : ZMod 2) = 0 by simp [mark]]
  rw [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_mul, sub_zero]
  ring

end ConductorDescent.Pentagon.Parity
