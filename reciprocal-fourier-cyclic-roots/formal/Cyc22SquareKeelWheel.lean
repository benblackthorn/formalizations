module

public import Cyc22SquareKeelChoice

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

section
variable {R : Type} [CommRing R]

/-- The ordered alternating minor of two free wave columns. -/
@[expose] def wheel (U V : Key → R) (a b : Key) := U a*V b - U b*V a

/-- Three-column alternating product expanded using two-row minors. -/
@[expose] def leg (U V F : Key → R) (a b z : Key) :=
  wheel U V a b * F z + wheel U V b z * F a + wheel U V z a * F b

/-- Difference of products of two three-column determinants at the last positions. -/
@[expose] def test (U V G K : Key → R) (a b c d : Key) :=
  leg U V G a b c * leg U V K a b d - leg U V G a b d * leg U V K a b c

theorem test_blind (U V F : Key → R) (a b : Key) :
    leg U V F a b a = 0 ∧ leg U V F a b b = 0 := by
  constructor <;> unfold leg wheel <;> ring

theorem drop_free (U V G K : Key → R) (a b z : Key) (u v α β : R)
    (A : u*U a+v*V a+α*G a+β*K a=0)
    (B : u*U b+v*V b+α*G b+β*K b=0)
    (Z : u*U z+v*V z+α*G z+β*K z=0) :
    α*leg U V G a b z+β*leg U V K a b z=0 := by
  calc
    _ = wheel U V a b*(u*U z+v*V z+α*G z+β*K z) +
        wheel U V b z*(u*U a+v*V a+α*G a+β*K a) +
        wheel U V z a*(u*U b+v*V b+α*G b+β*K b) := by
      unfold leg wheel
      ring
    _ = 0 := by rw [A,B,Z]; ring
end

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
