module

public import Cyc22PaleyBandSixUpperPower

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Reduce

/-- The substituted quartic and its sixth obstruction. The variable
z is b+m+m³, not the original linear coefficient. -/
abbrev tail (m z : F) := 5*m^2+3*m^4+3*m^6+3*m^3*z+2*z^2
/-- Quartic reduction specialized to the two remaining parameters. -/
abbrev test (m z : F) :=
  rolled m (1+m^2) (-m-m^3+z) (-2+m^2+m^4+2*m*z) 8

/-- At most eleven choices of each coefficient. The second test
checks a polynomial remainder, not four field-site labels. -/
theorem seventh : ∀ m z : F, tail m z = 0 → test m z = (0,1,0,0) →
    z = 0 ∧ m*(-2+m^2+m^4) = 0 := by
  decide

theorem long_factor {M : Keys} (hm : M.card = 4) {m z : F}
    (h : Quartic M m (1+m^2) (-m-m^3+z) (-2+m^2+m^4+2*m*z))
    (e : tail m z = 0) :
    ∀ x ∈ M, x*(x^2-1)*(x^2-9) = 0 := by
  obtain ⟨rfl,hc⟩ := seventh m z e (field_cut hm h)
  intro x hx
  have u : x^4-m*x^3+(1+m^2)*x^2+(-m-m^3)*x+(-2+m^2+m^4) = 0 := by
    rw [h x hx]
    ring
  calc
    _ = (x+m)*(x^4-m*x^3+(1+m^2)*x^2+(-m-m^3)*x+(-2+m^2+m^4)) -
        m*(-2+m^2+m^4) + 11*(x-x^3) := by ring
    _ = 0 := by rw [u,hc,show (11:F)=0 by decide]; ring

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
