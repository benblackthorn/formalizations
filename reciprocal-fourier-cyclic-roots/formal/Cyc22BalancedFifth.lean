module

import Cyc22SixColumnHigh
public import Cyc22BalancedEighth
public import Cyc22BalancedShortComparison

/-!
# Fifth signed price: the cubic and quadratic coefficients of the long polynomial
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem fifth_reduce (p a b v t : F)
    (r : 1*((9*p^2+2*p*v+8*b)+7*b) - p*(2*(v+2*p)) + t*(6*((0:F)+0)) +
          p^2*(10*((-2:F)+1)) = 0 ∧
        6*(7*a+10*a)-p*(6*((0:F)+0))+t*(10*((-2:F)+1)) = 0) :
    a = 7*t ∧ b = 4*p^2 := by
  have e : 6*p^2+4*b = 0 := by
    calc
      _ = (1*((9*p^2+2*p*v+8*b)+7*b) - p*(2*(v+2*p)) + t*(6*((0:F)+0)) +
            p^2*(10*((-2:F)+1))) + 11*(p^2-b) := by ring
      _ = 0 := by rw [r.1,eleven]; ring
  have d : t+3*a = 0 := by
    calc
      _ = (6*(7*a+10*a)-p*(6*((0:F)+0))+t*(10*((-2:F)+1))) + 11*(t-9*a) := by ring
      _ = 0 := by rw [r.2,eleven]; ring
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = 4*(t+3*a)-11*(t+a) := by ring
      _ = 0 := by rw [d,eleven]; ring
  · apply sub_eq_zero.mp
    calc
      _ = 3*(6*p^2+4*b)-11*(2*p^2+b) := by ring
      _ = 0 := by rw [e,eleven]; ring

theorem Located.fifth {P : Panel} {h : Tab} {t : F}
    (g : Located P h) (u : Short P (model h).p t) :
    (model h).a = 7*t ∧ (model h).b = 4*(model h).p^2 := by
  have e := Short.fifth u (Vflat g.lift (by decide : 5 ≤ 10))
  have z1 : Vc P h 5 1 = 1*(H h 4 4+H h 2 4) := by
    change fi 1*J P h 1 4 = _
    rw [fi_1,g.short 0 4]
  have z2 : Vc P h 5 2 = 6*(H h 5 3+H h 3 3) := by
    change fi 2*J P h 2 3 = _
    rw [fi_2,g.short 1 3]
  have z3 : Vc P h 5 3 = 2*(H h 6 2+H h 4 2) := by
    change fi 3*J P h 3 2 = _
    rw [fi_3,g.short 2 2]
  have z4 : Vc P h 5 4 = 6*(H h 7 1+H h 5 1) := by
    change fi 4*J P h 4 1 = _
    rw [fi_4,g.short 3 1]
  have z5 : Vc P h 5 5 = 10*(H h 8 0+H h 6 0) := by
    change fi 5*J P h 5 0 = _
    rw [fi_5,g.short 4 0]
  rw [z1,z2,z3,z4,z5,g.H44,H24 h,g.H53,H33 h,H42 h,g.H71,
    fifth_missing g.lift,g.H80,H6 g.lift] at e
  exact fifth_reduce _ _ _ (H h 6 2) t e

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
