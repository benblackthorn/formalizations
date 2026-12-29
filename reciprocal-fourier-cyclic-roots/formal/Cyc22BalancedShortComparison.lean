module

public import Cyc22BalancedPlacement

/-!
# Signed remainders use constancy, not zero, on the three physical short sites
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {P : Panel} {p t : F} {v : ℕ → F}

theorem Short.fifth (u : Short P p t) (e : ConstantOn P.D (poly v 5)) :
    v 1-p*v 3+t*v 4+p^2*v 5 = 0 ∧ v 2-p*v 4+t*v 5 = 0 := by
  obtain ⟨k,hk⟩ := e
  refine three_small P (v 0-k+t*v 3-p*t*v 5) _ _ ?_
  intro x hx
  calc
    _ = poly v 5 x - k - (x^3+p*x-t)*(v 3+x*v 4+(x^2-p)*v 5) := by
      rw [poly_5]; ring
    _ = 0 := by rw [hk x hx,u x hx]; ring

theorem Short.seventh (u : Short P p t) (e : ConstantOn P.D (poly v 7)) :
    v 1-p*v 3+t*v 4+p^2*v 5-2*p*t*v 6+(t^2-p^3)*v 7 = 0 ∧
    v 2-p*v 4+t*v 5+p^2*v 6-2*p*t*v 7 = 0 := by
  obtain ⟨k,hk⟩ := e
  refine three_small P (v 0-k+t*v 3-p*t*v 5+t^2*v 6+p^2*t*v 7) _ _ ?_
  intro x hx
  calc
    _ = poly v 7 x - k - (x^3+p*x-t)*
        (v 3+x*v 4+(x^2-p)*v 5+(x^3-p*x+t)*v 6+(x^4-p*x^2+t*x+p^2)*v 7) := by
      rw [poly_7]; ring
    _ = 0 := by rw [hk x hx,u x hx]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
