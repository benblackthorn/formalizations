module

public import ConductorDescent.Census24.Weights

/-!
# The matching equation

Expand the product of a forward and a reverse weight sum.
Writing the second site as x + t gives the prescribed counts
of directed digit differences at every lag, including zero.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- The required pooled count, with the zero lag included. -/
@[expose]
def demand (t : ZMod 24) (d : ZMod 5) : ℕ :=
  if t = 0 then (if d = 0 then 48 else 0) else if d = 0 then 8 else 10

/-- The weighted sum of the required pooled counts. -/
@[expose]
def target (r : ℕ) : ℕ :=
  ∑ t : ZMod 24, ∑ d : ZMod 5, demand t d * atom r (-t).val d.val

variable {r : ℕ}

theorem pooled {P : Words} (h : Valid P) (t : ZMod 24) (d : ZMod 5) :
    count (difference P.1 t) d + count (difference P.2 t) d = demand t d := by
  by_cases ht : t = 0
  · subst t
    by_cases hd : d = 0
    · subst d
      simp [count, difference, demand]
    simp [count, difference, demand, hd, Ne.symm hd]
  have hh := h.2.2 t ht d
  rw [demand, ite_eq_right ht]
  by_cases hd : d = 0 <;> simp only [hd, ite_true, ite_false] at hh ⊢ <;> omega

private theorem weighted (r : ℕ) (w : Word) (t : ZMod 24) :
    (∑ d : ZMod 5, count (difference w t) d * atom r (-t).val d.val) =
      ∑ x, atom r (-t).val (difference w t x).val := by
  simp only [count, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

private theorem inner (hr : r ∣ 24) (w : Word) (x : ZMod 24) :
    (∑ y, (factor r false x (w x) : ZMod (modulus r)) * factor r true y (w y)) =
      ∑ t, (atom r (-t).val (difference w t x).val : ZMod (modulus r)) := by
  rw [← Equiv.sum_comp (Equiv.addLeft x)
    (fun y => (factor r false x (w x) : ZMod (modulus r)) * factor r true y (w y))]
  refine sum_congr rfl fun t _ => ?_
  simp only [factor, Bool.false_eq_true, ite_false, ite_true, Equiv.coe_addLeft]
  rw [atom_mul hr, difference, sub_eq_add_neg, neg_add_rev,
    add_left_comm, add_neg_cancel, add_zero]

theorem convolution (hr : r ∣ 24) (w : Word) :
    (transform r false w : ZMod (modulus r)) * transform r true w =
      ↑(∑ t, ∑ d : ZMod 5, count (difference w t) d * atom r (-t).val d.val) := by
  rw [transform, transform, Nat.cast_sum, Nat.cast_sum, sum_mul]
  simp only [weighted, Nat.cast_sum, mul_sum, inner hr]
  rw [sum_comm]

theorem required (hr : r ∣ 24) {P : Words} (h : Valid P) :
    (transform r false P.1 : ZMod (modulus r)) * transform r true P.1 +
      (transform r false P.2 : ZMod (modulus r)) * transform r true P.2 = target r := by
  rw [convolution hr, convolution hr, ← Nat.cast_add]
  simp only [target, ← sum_add_distrib, ← Nat.add_mul, pooled h]

end ConductorDescent.Census24
