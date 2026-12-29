module

public import Cyc22SquareKeelGauge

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem half_image (x : HalfFrame) :
    travel (halfMap x) Y = {halfSpan x.2.2+x.2.1,-halfSpan x.2.2+x.2.1} := by
  have n : (10:Key) = -1 := by decide
  simp [travel,Y,moveKey,halfMap,n]

theorem quiet_two {a b : Key} (h : 2*a=2*b) : a=b :=
  mul_left_cancel₀ (by decide : (2:Key)≠0) h

theorem different (r m : Key) (n : r≠0) : r+m≠ -r+m := by
  intro e
  exact n (quiet_two (by linear_combination e))

theorem half_inverse {x y : HalfFrame} (b : x.1=y.1)
    (e : travel (halfMap x) Y=travel (halfMap y) Y) : x=y := by
  rw [half_image,half_image] at e
  have d := unordered (different _ _ (half_nz _)) e
  have p : x.2.1=y.2.1 := by
    apply quiet_two
    rcases d with ⟨a,c⟩|⟨a,c⟩ <;> linear_combination a+c
  have t : x.2.2=y.2.2 := by
    apply half_rigid
    rcases d with ⟨a,c⟩|⟨a,c⟩
    · left; apply quiet_two; linear_combination a-c
    · right; apply quiet_two; linear_combination a-c
  exact Prod.ext b (Prod.ext p t)

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
