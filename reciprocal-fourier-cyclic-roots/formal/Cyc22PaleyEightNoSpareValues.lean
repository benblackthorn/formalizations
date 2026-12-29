module

public import Cyc22PaleyEightNoSpareTaylor

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FiveCut

open CentralFold.QuadJets.Seven.Sixth

/-- Centered moment triple of the opposite quartet. -/
abbrev profile (t : Quartet) := datum (slots (opposite t))
/-- Seven times the second centered moment of the opposite quartet. -/
abbrev curvature (t : Quartet) := 7*(profile t).q
/-- Four times the sum of three squares minus the squared total. -/
abbrev offset (m : CentralFold.TripleJets.Labels) :=
  4*((m 0)^2+(m 1)^2+(m 2)^2) - (center3 m)^2

theorem value_at (t : Quartet) (m : CentralFold.TripleJets.Labels) (h x : F) (n : ℕ) :
    (polyAt t m h x).coeff n =
    weight m x * (termAt (profile t) (datum (border m x)) (h*x)).coeff n := by
  have e : polyAt t m h x =
      Polynomial.C (weight m x) * termAt (profile t) (datum (border m x)) (h*x) := by
    unfold polyAt balanced weight termAt profile
    ring
  rw [e,Polynomial.coeff_C_mul]

theorem border_form (m : CentralFold.TripleJets.Labels) (x : F) :
    4 * (datum (border m x)).q = 3*x^2 - 2*center3 m*x + offset m := by
  rw [four_center]
  simp only [mass,Fin.sum_univ_four]
  change 4*((m 0)^2+(m 1)^2+(m 2)^2+x^2) - (m 0+m 1+m 2+x)^2 = _
  unfold offset center3
  ring

theorem twice_div (x : F) : 4*(x/2) = 2*x := by
  rw [show (4:F) = 2*2 by decide,mul_assoc,mul_div_cancel₀ _ (by decide : (2:F) ≠ 0)]

theorem six_div (x : F) : 12*(x/6) = 2*x := by
  rw [show (12:F) = 2*6 by decide,mul_assoc,mul_div_cancel₀ _ (by decide : (6:F) ≠ 0)]

/-- Weighted third Schur coefficient for the opposite and bordered moment triples. -/
abbrev driftTerm (t : Quartet) (m : CentralFold.TripleJets.Labels) (x : F) :=
  12*weight m x*cubic (profile t) (datum (border m x))

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
