module

public import ConductorDescent.Census24.OddBitCondition
import Mathlib.Tactic.Ring

/-!
# The first moment of the odd autocorrelation

Fix a projected difference d. The sum over the second endpoint
has three terms unless the first endpoint lies over d. The sum
over the first endpoint has the analogous exception over −d.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

variable {q : ℕ} [NeZero q] {u : Word q}

/-- First moment on one projected digit. -/
@[expose]
def weight (f : Digit q → ℕ) (d : ZMod 5) : ZMod q :=
  ∑ a, if reduce q a = d then (f a : ZMod q)*label q a else 0

theorem weight_sum (hq : q.Coprime 5) (f : Digit q → ℕ) (d : ZMod 5) :
    weight f d = ∑ x, (f (pairDigit hq d x) : ZMod q) * x := by
  rw [weight, ← sum_labels hq (fun a => (f a : ZMod q) * label q a)]
  simp only [pairDigit_label]

private theorem edges (u : Word q) (d : ZMod 5) : weight (overlap u) d =
    ∑ x, ∑ y, if reduce q x - reduce q y = d then
      (half u x : ZMod q) * half u y * (label q x - label q y) else 0 := by
  simp only [weight, overlap, Nat.cast_sum, Nat.cast_mul, sum_mul, ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft a)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, map_sub]

private theorem first (hp : Profile (reduce q ∘ u)) (d : ZMod 5) :
    (∑ x, ∑ y, if reduce q x - reduce q y = d then
      (half u x : ZMod q) * half u y * label q x else 0) =
    (∑ x, (half u x : ZMod q)*label q x)*3 - weight (half u) d*3 := by
  rw [weight, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hh (y : Digit q) :
      (if reduce q x - reduce q y = d then
        (half u x : ZMod q) * half u y * label q x else 0) =
      (half u x : ZMod q) * label q x *
        (↑(if reduce q y = reduce q x - d then half u y else 0 : ℕ) : ZMod q) := by
    have he : reduce q x - reduce q y = d ↔ reduce q y = reduce q x - d := by
      rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add', eq_comm]
    simp only [he, Nat.cast_ite]
    split
    · exact mul_right_comm _ _ _
    rw [Nat.cast_zero, mul_zero]
  simp only [hh, ← mul_sum, ← Nat.cast_sum, projection hp, sub_eq_zero]
  split_ifs <;> simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, sub_self,
    zero_mul, sub_zero]

theorem overlap_weight (hp : Profile (reduce q ∘ u)) (d : ZMod 5) :
    weight (overlap u) d = (weight (half u) (-d) - weight (half u) d)*3 := by
  rw [edges]
  have hh (x y : Digit q) :
      (if reduce q x - reduce q y = d then
        (half u x : ZMod q) * half u y * (label q x - label q y) else 0) =
      (if reduce q x - reduce q y = d then
        (half u x : ZMod q) * half u y * label q x else 0) -
      (if reduce q y - reduce q x = -d then
        (half u y : ZMod q) * half u x * label q y else 0) := by
    simp only [← neg_sub (reduce q x) (reduce q y), neg_inj]
    split_ifs <;> ring
  simp only [hh, sum_sub_distrib]
  rw [first hp, sum_comm (f := fun x y => if reduce q y - reduce q x = -d then
    (half u y : ZMod q) * half u x * label q y else 0), first hp]
  ring

end Parity

end ConductorDescent.Census24.OddLabels
