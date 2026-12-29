module

public import Cyc22SquareKeelRemainder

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

/-- Monic vanishing polynomial on the actual high-bit body. -/
@[expose] def vane := @Cyc22.Rect.Grading.Regular.Singleton.nodePoly
/-- Pointwise product of the input with its support factor. -/
@[expose] def damp (S : Finset Key) (u : Key → Key) (z : Key) : Key := u z * vane S z

theorem vanish_here {S : Finset Key} {z : Key} (h : z∈S) : vane S z=0 := by
  unfold vane
  exact Finset.prod_eq_zero h (sub_self z)

theorem damp_here (S : Finset Key) (u : Key → Key) (i : ℕ) :
    moments S (damp S u) i=0 := by
  apply Finset.sum_eq_zero
  intro z h
  rw [damp,vanish_here h,mul_zero,zero_mul]

theorem damp_empty (u : Key → Key) : damp ∅ u=u := by
  funext z
  simp [damp,vane,Singleton.nodePoly]

end Keel

end Regular

end Grading

end Cyc22.Rect
