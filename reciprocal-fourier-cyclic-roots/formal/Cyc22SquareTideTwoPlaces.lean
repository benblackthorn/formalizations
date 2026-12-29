module

public import Cyc22SquareTideCoefficientBound

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Recovery
open Cyc22.Eleven
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The missing-pivot test at the ith evaluation point of the first set. -/
@[expose] def leftCell (A : SignedTen) (i : Fin 10) : Bool := blank 10 (sample A (leftPlaces i))
/-- The missing-pivot test at the ith evaluation point of the second set. -/
@[expose] def rightCell (A : SignedTen) (i : Fin 10) : Bool := blank 10 (sample A (rightPlaces i))

/-- The missing-pivot test succeeds at every point of both sets. -/
@[expose] def darkness (A : SignedTen) : Bool :=
  decide (∀ i,leftCell A i=true) && decide (∀ i,rightCell A i=true)

/-- Not a positive assertion from one place. The bridge uses the proved
bound on the signed integers, then decodes both lists at once. -/
theorem darkness_iff {q : ℂ} (hq : IsPrimitiveRoot q 22) (A : SignedTen) :
    darkness A=true ↔ (sample A (-q)).det=0 := by
  rw [exact_marks hq A]
  simp only [darkness,Bool.and_eq_true,decide_eq_true_eq,leftCell,rightCell,blank_det]

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
