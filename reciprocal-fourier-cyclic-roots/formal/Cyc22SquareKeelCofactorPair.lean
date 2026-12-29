module

public import Cyc22SquareKeelTrineSingle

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

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- Difference of function values at two opposite displacements. -/
@[expose] def chord {R : Type} [CommRing R] (f : Key → R) (a b : Key) :=
  f (a-b)-f (b-a)

theorem chord_live {q : ℂ} (hq : IsPrimitiveRoot q 22) {a b : Key} (h : a≠b) :
    chord (W q) a b≠0 := by
  apply sub_ne_zero.mpr
  apply original_distinct hq
  intro e
  have m : (2:Key)*(a-b)=0 := by linear_combination e
  exact mul_ne_zero (by decide : (2:Key)≠0) (sub_ne_zero.mpr h) m

theorem chord_read {q : ℂ} (hq : IsPrimitiveRoot q 22) (a b : Key) :
    chord (W q) a b = W q a * W q (-b) - W q b * W q (-a) := by
  rw [chord,sub_eq_add_neg a b,sub_eq_add_neg b a,
    Shared93.W_add hq,Shared93.W_add hq]

theorem cofactor_law {A B C D E F x y z : ℂ}
    (n : A*E-B*D≠0) :
    (x*A+y*B+z*C=0 ∧ x*D+y*E+z*F=0) ↔
    ∃ w,x=w*(B*F-C*E) ∧ y=w*(C*D-A*F) ∧ z=w*(A*E-B*D) := by
  constructor
  · rintro ⟨p,r⟩
    refine ⟨z/(A*E-B*D),?_,?_,?_⟩
    · rw [div_mul_eq_mul_div,eq_div_iff n]
      linear_combination E*p-B*r
    · rw [div_mul_eq_mul_div,eq_div_iff n]
      linear_combination A*r-D*p
    · field_simp
  · rintro ⟨w,rfl,rfl,rfl⟩
    constructor <;> ring

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
