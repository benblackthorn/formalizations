module

public import Cyc22BalancedPlacement

/-!
# Recurrences after locating the shared slot, still on the same integral lift
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {P : Panel} {h : Tab}

/-- A single relation is retained throughout both higher comparisons. -/
structure Located (P : Panel) (h : Tab) : Prop where
  lift : Lift P.cut h
  pair : Opposite P 0

variable (g : Located P h)

include g

theorem Located.short (j m : ℕ) :
    J P h (j+1) m = H h (j+4) m + H h (j+2) m := by
  rw [signed_shift g.lift g.pair]
  ring

theorem Located.long (j m : ℕ) :
    H h (j+7) m = -2*H h (j+5) m - H h (j+3) m + 4*H h (j+1) m := by
  rw [seven_shift g.lift g.pair]
  ring

theorem Located.H80 : H h 8 0 = -2 := by
  rw [g.long 1 0,H6 g.lift,Hlow (j := 4) (m := 0) g.lift (by decide),
    Hlow (j := 2) (m := 0) g.lift (by decide)]
  ring

theorem Located.H71 : H h 7 1 = 0 := by
  rw [g.long 0 1,fifth_missing g.lift,Hlow (j := 3) (m := 1) g.lift (by decide),
    Hlow (j := 1) (m := 1) g.lift (by decide)]
  ring

theorem Located.H100 : H h 10 0 = 3 := by
  rw [g.long 3 0,g.H80,H6 g.lift,Hlow (j := 4) (m := 0) g.lift (by decide)]
  ring

theorem Located.H91 : H h 9 1 = 0 := by
  rw [g.long 2 1,g.H71,fifth_missing g.lift,Hlow (j := 3) (m := 1) g.lift (by decide)]
  ring

theorem Located.H82 : H h 8 2 = -2*H h 6 2 - 2*(model h).p := by
  rw [g.long 1 2,H42 h,Hlow (j := 2) (m := 2) g.lift (by decide)]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
