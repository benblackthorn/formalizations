module

public import ConductorDescent.Applications.DigitEliminate
import Mathlib.Algebra.Field.ZMod

/-!
# Triangularity and free columns

A pivot is absent exactly when all eligible entries are zero.
The pivot rows have zeros in all earlier columns, and clearing
the first k columns leaves them zero throughout the matrix.
-/

public section

namespace ConductorDescent.DigitCheck

variable {w p n m k j l : ℕ} {M : ℕ → Lanes}

private theorem chosen_zero (hp : p < w) (hl : l < n)
    (h : ∀ i < m, coeff w p l (M i) = 0) : coeff w p l (chosen w n M j m) = 0 := by
  induction m with
  | zero => rw [chosen, coeff, at_blank]
  | succ m ih =>
    rw [chosen_coeff hp hl, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
    split <;> rfl

private theorem missed (hp : p < w) (hj : j < n)
    (h : coeff w p j (chosen w n M j m) = 0) : ∀ i < m, coeff w p j (M i) = 0 := by
  induction m with
  | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ m ih =>
    rw [chosen_coeff hp hj] at h
    split at h
    · contradiction
    rename_i he
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
    · exact ih h i hl
    exact not_not.mp he

theorem clear_coeff (hp : p < w) (hl : l < n) (i : ℕ) :
    coeff w p l (clear w n m M (j + 1) i) =
      coeff w p l (clear w n m M j i) -
      coeff w p j (clear w n m M j i) * coeff w p l (pivot w n m M j) := by
  rw [clear, coeff, at_diff, at_times]
  have he := coeff_broadcast hp hl (get w j (clear w n m M j i))
  unfold coeff at he
  rw [he, at_get]
  rfl

theorem pivot_monic (hp : p < w) (hj : j < n)
    (h : coeff w p j (pivot w n m M j) ≠ 0) : coeff w p j (pivot w n m M j) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [pivot, normal_coeff hp hj] at h ⊢
  exact inv_mul_cancel₀ (right_ne_zero_of_mul h)

theorem clear_zero (hp : p < w) (hk : k ≤ n) (hl : l < k) {i : ℕ} (hi : i < m) :
    coeff w p l (clear w n m M k i) = 0 := by
  induction k generalizing l i with
  | zero => omega
  | succ k ih =>
    have hj : k < n := hk
    rw [clear_coeff hp (hl.trans_le hk)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h | he
    · have hx : coeff w p l (pivot w n m M k) = 0 := by
        rw [pivot, normal_coeff hp (h.trans hj), chosen_zero hp (h.trans hj)
          (fun _ h' => ih hj.le h h'), mul_zero]
      rw [ih hj.le h hi, hx, mul_zero, sub_zero]
    subst l
    by_cases hz : coeff w p k (chosen w n (clear w n m M k) k m) = 0
    · rw [missed hp hj hz i hi, zero_mul, sub_zero]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [pivot, normal_coeff hp hj, inv_mul_cancel₀ hz, mul_one, sub_self]

theorem pivot_lower (hp : p < w) (hj : j < n) (hl : l < j) :
    coeff w p l (pivot w n m M j) = 0 := by
  rw [pivot, normal_coeff hp (hl.trans hj), chosen_zero hp (hl.trans hj)
    (fun _ hi => clear_zero hp hj.le hl hi), mul_zero]

end ConductorDescent.DigitCheck
