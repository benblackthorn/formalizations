module

import Cyc22SixColumnHigh
public import Cyc22BalancedSeventhRaw
public import Cyc22BalancedFifth

/-!
# Cancel the vertical moments by the fifth- and seventh-order identities
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem remaining (p t c v : F)
    (h₁ : -1662*p^3-5*p^2*v+120*p*(4*p^2)+6*t^2+96*t*(7*t)+17*(7*t)^2+15*(4*p^2)*v = 0)
    (h₂ : -32*p*t-66*p*(7*t)-10*t*v+102*(7*t)*v+30*c = 0) :
    t^2 = 4*p^3 ∧ c = 4*p*t := by
  have i : 6*p^3+4*t^2 = 0 := by
    calc
      _ = (-1662*p^3-5*p^2*v+120*p*(4*p^2)+6*t^2+96*t*(7*t)+17*(7*t)^2+15*(4*p^2)*v)
          + 11*(108*p^3-5*p^2*v-137*t^2) := by ring
      _ = 0 := by rw [h₁,eleven]; ring
  have j : p*t+8*c = 0 := by
    calc
      _ = (-32*p*t-66*p*(7*t)-10*t*v+102*(7*t)*v+30*c)
          + 11*(45*p*t-64*t*v-2*c) := by ring
      _ = 0 := by rw [h₂,eleven]; ring
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = 3*(6*p^3+4*t^2) - 11*(2*p^3+t^2) := by ring
      _ = 0 := by rw [i,eleven]; ring
  · apply sub_eq_zero.mp
    calc
      _ = 7*(p*t+8*c) - 11*(p*t+5*c) := by ring
      _ = 0 := by rw [j,eleven]; ring

theorem Located.seventh {P : Panel} {h : Tab} {t : F}
    (g : Located P h) (u : Short P (model h).p t) :
    t^2 = 4*(model h).p^3 ∧ (model h).c = 4*(model h).p*t := by
  obtain ⟨ha,hb⟩ := g.fifth u
  have eq := EqSeven.raw (g.raw_seven u) (model_constant g.lift)
  rw [ha,hb] at eq
  exact remaining _ _ _ (H h 6 2) eq.1 eq.2

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
