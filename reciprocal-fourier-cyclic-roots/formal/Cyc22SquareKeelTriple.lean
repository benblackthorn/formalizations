module

public import Cyc22SquareKeelBoth

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem three_decide {a b c : Key} {M : Finset Key}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (m : M.card=6)
    (clear : secant (vane M) a b c ≠ 0) :
    permits M {a,b,c} 7 2 := by
  intro v k d
  have e := quiet_secant (by decide : 2≤2) k (quiet_vane d (by omega)) a b
  have l : secant (vane M) a b a=0 := by unfold secant; ring
  have r : secant (vane M) a b b=0 := by unfold secant; ring
  have t : v c=0 := by
    unfold quiet at e
    rw [Finset.sum_insert (by simp [ab,ac]), Finset.sum_insert (by simp [bc]),
      Finset.sum_singleton,l,r,mul_zero,mul_zero,zero_add,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right clear
  apply last_two (a:=a) (b:=b) (by decide : 2≤2) k
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with h|h
    · exact .inl h
    · exact .inr (.inl h)
  · intro i hi na nb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [(hi.resolve_left na).resolve_left nb]
    exact t

end Keel

end Regular

end Grading

end Cyc22.Rect
