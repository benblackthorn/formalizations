module

public import Cyc22PaleyEightNoSpareMoments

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

/-- Vanishing product constraint at the second coefficient. -/
abbrev secondLaw (h b p : F) := (2*h^2 + 3*b)*p = 0
/-- Third coefficient relation involving both lower moments and the residual term. -/
abbrev thirdLaw (h b s p r z : F) :=
  (2*h^3 + 9*b*h)*r - 6*s*b*h*p + z = 0

theorem paired_moment {h j b s p r z : F}
    (ne : h ≠ j) (v : p ≠ 0) (a : secondLaw h b p) (c : secondLaw j b p)
    (u : thirdLaw h b s p r z) (w : thirdLaw j b s p r z) : r = s*p := by
  have e := (mul_eq_zero.mp a).resolve_right v
  have f := (mul_eq_zero.mp c).resolve_right v
  have g : h+j = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:F) ≠ 0) (sub_ne_zero.mpr ne))
    linear_combination e - f
  have t : j = -h := by linear_combination g
  subst j
  have m : h ≠ 0 := by
    intro k
    exact ne (by rw [k,neg_zero])
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (8:F) ≠ 0) (pow_ne_zero 3 m))
  unfold thirdLaw at u w
  linear_combination (6*h*r - 4*h*s*p)*e - u + w

theorem opposing {Y : Keys} {m : CentralFold.TripleJets.Labels} {t : Quartet} {h j b z : F}
    (e : Test Y m t h j)
    (a : powerAt Y m 0 = 0) (c : powerAt Y m 1 = 0)
    (v : secondLaw h b (powerAt Y m 2)) (w : secondLaw j b (powerAt Y m 2))
    (r : thirdLaw h b (center3 m) (powerAt Y m 2) (powerAt Y m 3) z)
    (u : thirdLaw j b (center3 m) (powerAt Y m 2) (powerAt Y m 3) z) : False := by
  obtain ⟨p,n⟩ := triple_obstruction e.three e.separate e.away a c
  exact n (paired_moment e.distinct p v w r u)

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
