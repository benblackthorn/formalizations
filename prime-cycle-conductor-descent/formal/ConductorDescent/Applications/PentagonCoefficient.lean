module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One coefficient of a finite generating function

In a base larger than the total number of summands, a sum of
powers of the base records the multiplicity of each exponent.
Read one coefficient by division and reduction.
-/

public section

namespace ConductorDescent.Pentagon.Count

variable {α : Type} {A : Finset α} {B : ℕ}

private theorem lower (h : A.card < B) (f : α → ℕ) (t : ℕ) :
    (∑ i ∈ A, if f i < t then B^(f i) else 0) < B^t := by
  cases t with
  | zero => simp
  | succ t =>
    have hu : (∑ i ∈ A, if f i < t+1 then B^(f i) else 0) ≤ ∑ _ ∈ A, B^t := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · next ht => exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ ht)
      exact Nat.zero_le _
    rw [Finset.sum_const] at hu
    rw [pow_succ, Nat.mul_comm (B^t)]
    exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by omega)))

private theorem split (B i t : ℕ) :
    B^i = (if i < t then B^i else 0) +
      B^t * ((if i = t then 1 else 0) + B * if t < i then B^(i-(t+1)) else 0) := by
  rcases lt_trichotomy i t with hi | rfl | hi
  · simp [hi, hi.ne, Nat.not_lt.mpr hi.le]
  · simp
  simp only [ite_eq_right (Nat.not_lt.mpr hi.le), ite_eq_right hi.ne',
    ite_eq_left hi, Nat.zero_add]
  rw [← Nat.mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le hi]

theorem coefficient (h : A.card < B) (f : α → ℕ) (t : ℕ) :
    ((∑ i ∈ A, B^(f i)) / B^t) % B = (A.filter (fun i => f i = t)).card := by
  let lo := ∑ i ∈ A, if f i < t then B^(f i) else 0
  let hi := ∑ i ∈ A, if t < f i then B^(f i-(t+1)) else 0
  have he : (∑ i ∈ A, B^(f i)) =
      lo + B^t * ((A.filter (fun i => f i = t)).card + B * hi) := by
    unfold lo hi
    rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => split _ _ _
  rw [he, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt (lower h f t),
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
      ((Finset.card_filter_le _ _).trans_lt h)]

end ConductorDescent.Pentagon.Count
