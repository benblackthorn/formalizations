module

public import Cyc22BalancedTenth
public import Cyc22BalancedShortComparison

/-!
# Seventh signed price before using the fifth-order constraints
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Raw signed prices. These combinations use small integer representatives
of the factorials; the two reductions below are integral identities. -/
abbrev EqSeven (p t a b c f v w : F) : Prop :=
  1*((7*p^3+9*p^2*v+2*p*b+2*p*w+4*a^2+8*b*v+5*f)+(4*p*b+7*b*v+8*f)) -
    p*(2*(w+(9*p^2+2*p*v+8*b))) + t*(6*(9*a+7*a)) +
    p^2*(10*((-2*v-2*p)+v)) - 2*p*t*(9*((0:F)+0)) + (t^2-p^3)*(6*((3:F) + -2)) = 0 ∧
  6*((4*p*a+7*a*v+3*c)+(p*a+10*a*v+2*c)) -
    p*(6*(9*a+7*a)) + t*(10*((-2*v-2*p)+v)) + p^2*(9*((0:F)+0)) -
    2*p*t*(6*((3:F) + -2)) = 0

theorem Located.raw_seven {P : Panel} {h : Tab} {t : F}
    (g : Located P h) (u : Short P (model h).p t) :
    EqSeven (model h).p t (model h).a (model h).b (model h).c (model h).f
      (H h 6 2) (H h 6 4) := by
  have e := Short.seventh u (Vflat g.lift (by decide : 7 ≤ 10))
  have z1 : Vc P h 7 1 = 1*(H h 4 6+H h 2 6) := by
    change fi 1*J P h 1 6 = _
    rw [fi_1,g.short 0 6]
  have z2 : Vc P h 7 2 = 6*(H h 5 5+H h 3 5) := by
    change fi 2*J P h 2 5 = _
    rw [fi_2,g.short 1 5]
  have z3 : Vc P h 7 3 = 2*(H h 6 4+H h 4 4) := by
    change fi 3*J P h 3 4 = _
    rw [fi_3,g.short 2 4]
  have z4 : Vc P h 7 4 = 6*(H h 7 3+H h 5 3) := by
    change fi 4*J P h 4 3 = _
    rw [fi_4,g.short 3 3]
  have z5 : Vc P h 7 5 = 10*(H h 8 2+H h 6 2) := by
    change fi 5*J P h 5 2 = _
    rw [fi_5,g.short 4 2]
  have z6 : Vc P h 7 6 = 9*(H h 9 1+H h 7 1) := by
    change fi 6*J P h 6 1 = _
    rw [fi_6,g.short 5 1]
  have z7 : Vc P h 7 7 = 6*(H h 10 0+H h 8 0) := by
    change fi 7*J P h 7 0 = _
    rw [fi_7,g.short 6 0]
  rw [z1,z2,z3,z4,z5,z6,z7,g.H46,g.H26,g.H55,g.H35,g.H44,g.H73,g.H53,
    g.H82,g.H91,g.H71,g.H100,g.H80] at e
  exact e

theorem EqSeven.raw {p t a b c f v w : F} (e : EqSeven p t a b c f v w)
    (hf : f = 10*p*b+a^2-125*p^3) :
    -1662*p^3-5*p^2*v+120*p*b+6*t^2+96*t*a+17*a^2+15*b*v = 0 ∧
    -32*p*t-66*p*a-10*t*v+102*a*v+30*c = 0 := by
  subst f
  constructor
  · calc
      _ = 1*((7*p^3+9*p^2*v+2*p*b+2*p*w+4*a^2+8*b*v+5*(10*p*b+a^2-125*p^3))+
          (4*p*b+7*b*v+8*(10*p*b+a^2-125*p^3))) -
          p*(2*(w+(9*p^2+2*p*v+8*b))) + t*(6*(9*a+7*a)) +
          p^2*(10*((-2*v-2*p)+v)) - 2*p*t*(9*((0:F)+0)) +
          (t^2-p^3)*(6*((3:F) + -2)) := by ring
      _ = 0 := e.1
  · calc
      _ = 6*((4*p*a+7*a*v+3*c)+(p*a+10*a*v+2*c)) -
          p*(6*(9*a+7*a)) + t*(10*((-2*v-2*p)+v)) + p^2*(9*((0:F)+0)) -
          2*p*t*(6*((3:F) + -2)) := by ring
      _ = 0 := e.2

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
