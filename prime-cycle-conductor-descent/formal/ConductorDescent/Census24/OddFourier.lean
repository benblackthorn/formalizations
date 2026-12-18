module

public import ConductorDescent.Census24.OddCharacter
import Mathlib.Tactic.Ring

/-!
# Evaluating a row on its odd sites

The two linear forms at inverse characters multiply to the
transform of the autocorrelation. The contribution of the
mark makes the sum of the two row products fifty.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.Parameters

variable {q : ℕ} [NeZero q] (s : Parameters)

/-- A linear sum over the odd column. -/
@[expose]
def line (u : Word q) (back : Bool) :=
  ∑ a, (half u a : ZMod s.p) * s.chi (if back then -a else a)

/-- The two linear evaluations with the mark restored. -/
@[expose]
def square (u : Word q) :=
  (1 + 2*s.line u false) * (1 + 2*s.line u true)

variable {s}

private theorem correlation (h : s.Good q) (u : Word q) :
    ∑ a, (overlap u a : ZMod s.p) * s.chi a = s.line u false * s.line u true := by
  simp only [line, Bool.false_eq_true, ite_false, ite_true, overlap, Nat.cast_sum,
    Nat.cast_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft x), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [sub_eq_add_neg, add h]
  ring

private theorem evaluate (h : s.Good q) (u : Word q) :
    s.square u = 1 + 2 * ∑ a, (norm u a : ZMod s.p)*s.chi a := by
  have he : (∑ a, (half u (-a) : ZMod s.p)*s.chi a) = s.line u true := by
    rw [← Equiv.sum_comp (Equiv.neg (Digit q))]
    simp only [Equiv.neg_apply, neg_neg, line, ite_true]
  have hf := correlation h u
  simp only [norm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul, sum_add_distrib]
  rw [he]
  have hx : (∑ a, 2 * (overlap u a : ZMod s.p) * s.chi a) =
      2 * (s.line u false * s.line u true) := by
    rw [← hf, mul_sum]
    simp only [mul_assoc]
  rw [hx, square]
  have hg : (∑ a, (half u a : ZMod s.p)*s.chi a) = s.line u false := rfl
  rw [hg]
  ring

theorem fifty (hq : q.Coprime 5) (h : s.Good q) {u v : Word q}
    (hu : Complete u) (hv : Complete v) (hp : Pooled u v) :
    s.square u + s.square v = 50 := by
  rw [evaluate h, evaluate h, add_add_add_comm, ← mul_add, pooled hq h hu hv hp]
  norm_num

end Parity.Parameters

end ConductorDescent.Census24.OddLabels
