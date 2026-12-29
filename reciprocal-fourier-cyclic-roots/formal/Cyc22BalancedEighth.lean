module

import Cyc22SixColumnHigh
public import Cyc22BalancedLongComparison

/-!
# The eighth quotient determines the four needed mixed moments
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {P : Panel} {h : Tab} (g : Located P h)

include g

theorem Located.H53 : H h 5 3 = 7*(model h).a := by
  have e := g.eight.five
  change fi 5*H h 5 3 = 5*(model h).p*0+(model h).a*4+(model h).c*0 at e
  rw [fi_5] at e
  calc
    _ = 10*(10*H h 5 3) := by rw [← mul_assoc,show (10:F)*10 = 1 by decide,one_mul]
    _ = 7*(model h).a+11*(3*(model h).a) := by rw [e]; ring
    _ = _ := by rw [eleven,zero_mul,add_zero]

theorem Located.H44 : H h 4 4 =
    9*(model h).p^2 + 2*(model h).p*H h 6 2 + 8*(model h).b := by
  have e := g.eight.four
  change fi 4*H h 4 4 = 5*(model h).p*(2*(model h).p+9*H h 6 2) +
    (model h).a*0 + (model h).b*4 + (model h).f*0 at e
  rw [fi_4] at e
  calc
    _ = 2*(6*H h 4 4) := by rw [← mul_assoc,show (2:F)*6 = 1 by decide,one_mul]
    _ = (9*(model h).p^2 + 2*(model h).p*H h 6 2 + 8*(model h).b) +
        11*((model h).p^2+8*(model h).p*H h 6 2) := by rw [e]; ring
    _ = _ := by rw [eleven,zero_mul,add_zero]

theorem Located.H35 : H h 3 5 =
    (model h).p*(model h).a + 10*(model h).a*H h 6 2 + 2*(model h).c := by
  have e := g.eight.three
  change fi 3*H h 3 5 =
    (model h).a*(2*(model h).p+9*H h 6 2)+(model h).b*0+(model h).c*4 at e
  rw [fi_3] at e
  calc
    _ = 6*(2*H h 3 5) := by rw [← mul_assoc,show (6:F)*2 = 1 by decide,one_mul]
    _ = ((model h).p*(model h).a + 10*(model h).a*H h 6 2 + 2*(model h).c) +
        11*((model h).p*(model h).a+4*(model h).a*H h 6 2+2*(model h).c) := by rw [e]; ring
    _ = _ := by rw [eleven,zero_mul,add_zero]

theorem Located.H26 : H h 2 6 =
    4*(model h).p*(model h).b+7*(model h).b*H h 6 2+8*(model h).f := by
  have e := g.eight.two
  change fi 2*H h 2 6 =
    (model h).b*(2*(model h).p+9*H h 6 2)+(model h).c*0+(model h).f*4 at e
  rw [fi_2] at e
  calc
    _ = 2*(6*H h 2 6) := by rw [← mul_assoc,show (2:F)*6 = 1 by decide,one_mul]
    _ = (4*(model h).p*(model h).b+7*(model h).b*H h 6 2+8*(model h).f) +
        11*((model h).b*H h 6 2) := by rw [e]; ring
    _ = _ := by rw [eleven,zero_mul,add_zero]

theorem Located.H73 : H h 7 3 = 9*(model h).a := by
  rw [g.long 0 3,g.H53,H33 h,Hlow (j := 1) (m := 3) g.lift (by decide)]
  calc
    _ = 9*(model h).a-11*(3*(model h).a) := by ring
    _ = _ := by rw [eleven,zero_mul,sub_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
