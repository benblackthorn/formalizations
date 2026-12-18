module

public import ConductorDescent.Interval.MomentAlgebra

/-!
# Opposite grade moments

The inversion of a colour with its one-unit borrow is
an involution. Exchanging the marks recovers the other
marked value from the conjugate difference and
the trace of the first marked value.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

theorem involution (x : K) : bar (bar x) = x := by
  have all : ∀ i : Fin 729, let y : K := ⟨i.val, Nat.le_of_lt_succ i.isLt⟩;
      bar (bar y) = y := by decide +kernel
  exact all ⟨x.val, Nat.lt_succ_of_le x.bound⟩

theorem reflected (x : K) : reflect (reflect x) = x := by
  rw [reflect,reflect,map_mul,← mul_assoc,unit,one_mul,involution]

theorem other_mark {a b : K} (h : a + b = bar (a + b)) :
    -bar (a-b) - tr a = b := by
  have eq := mark (a := b) (b := a) (by rwa [add_comm])
  rw [← map_neg, neg_sub, eq]

theorem reflect_left (x y : K) : chi (-1) * (y * bar x) = y * reflect x := by
  rw [reflect, mul_left_comm]

end ConductorDescent.Interval.Moment
