module

import Cyc22SixColumnHigh
public import Cyc22BalancedEighth

/-!
# The tenth quotient with a free constant and a free vertical moment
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

theorem Located.ten :
    Middle (model h) (Uc h 10)
      (4*(model h).p^2+2*(model h).p*H h 6 2+3*(model h).b+9*H h 6 4)
      (2*(model h).a) (8*(model h).p+4*H h 6 2) 8 := by
  apply compare_ten g.lift _ (Uflat g.lift (by decide : 10 ≤ 10))
  · change fi 6*H h 6 4 = _
    rw [fi_6]
    symm
    calc
      _ = 9*H h 6 4 + 11*(4*(model h).p^2+2*(model h).p*H h 6 2+(model h).b) := by ring
      _ = _ := by rw [eleven,zero_mul,add_zero]
  · change fi 7*H h 7 3 = _
    rw [fi_7,g.H73]
    calc
      _ = (2*(model h).a+(model h).a*8)+11*(4*(model h).a) := by ring
      _ = _ := by rw [eleven,zero_mul,add_zero]
  · change fi 8*H h 8 2 = _
    rw [fi_8,g.H82]
    calc
      _ = ((8*(model h).p+4*H h 6 2)+5*(model h).p*8) -
          11*(6*(model h).p+2*H h 6 2) := by ring
      _ = _ := by rw [eleven,zero_mul,sub_zero]
  · change fi 9*H h 9 1 = _
    rw [g.H91,mul_zero]
  · change fi 10*H h 10 0 = _
    rw [fi_10,g.H100]; decide

theorem Located.H55 : H h 5 5 =
    4*(model h).p*(model h).a + 7*(model h).a*H h 6 2 + 3*(model h).c := by
  have e := g.ten.five
  change fi 5*H h 5 5 = 5*(model h).p*(2*(model h).a)+
    (model h).a*(8*(model h).p+4*H h 6 2)+(model h).c*8 at e
  rw [fi_5] at e
  calc
    _ = 10*(10*H h 5 5) := by rw [← mul_assoc,show (10:F)*10 = 1 by decide,one_mul]
    _ = (4*(model h).p*(model h).a + 7*(model h).a*H h 6 2 + 3*(model h).c) +
        11*(16*(model h).p*(model h).a+3*(model h).a*H h 6 2+7*(model h).c) := by
          rw [e]; ring
    _ = _ := by rw [eleven,zero_mul,add_zero]

theorem Located.H46 : H h 4 6 =
    7*(model h).p^3 + 9*(model h).p^2*H h 6 2 + 2*(model h).p*(model h).b +
    2*(model h).p*H h 6 4 + 4*(model h).a^2 + 8*(model h).b*H h 6 2 + 5*(model h).f := by
  have e := g.ten.four
  change fi 4*H h 4 6 =
    5*(model h).p*(4*(model h).p^2+2*(model h).p*H h 6 2+3*(model h).b+9*H h 6 4) +
    (model h).a*(2*(model h).a) + (model h).b*(8*(model h).p+4*H h 6 2) +
    (model h).f*8 at e
  rw [fi_4] at e
  calc
    _ = 2*(6*H h 4 6) := by rw [← mul_assoc,show (2:F)*6 = 1 by decide,one_mul]
    _ = (7*(model h).p^3 + 9*(model h).p^2*H h 6 2 + 2*(model h).p*(model h).b +
        2*(model h).p*H h 6 4 + 4*(model h).a^2 + 8*(model h).b*H h 6 2 + 5*(model h).f) +
        11*(3*(model h).p^3+(model h).p^2*H h 6 2+4*(model h).p*(model h).b+
          8*(model h).p*H h 6 4+(model h).f) := by rw [e]; ring
    _ = _ := by rw [eleven,zero_mul,add_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
