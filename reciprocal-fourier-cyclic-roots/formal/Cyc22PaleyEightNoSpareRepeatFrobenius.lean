module

public import Cyc22PaleyEightNoSpareRepeatQuartic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → wing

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

namespace Repeated

open FiveCut FourCut

/-- Only x−1 and x+1 are cancelled. In particular x=0 is admitted. -/
theorem full_polynomial {x : F} (h : x ∉ wing) :
    x*(x^8+x^6+x^4+x^2+1) = 0 := by
  simp only [wing,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  apply mul_left_cancel₀
    (mul_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2))
  have e : x^11 = x := ZMod.pow_card x
  linear_combination e

theorem retained_polynomial {X : Keys} {d : F} (g : FourRoots (rest X) 0 5 0 d)
    (x : F) (h : x ∈ rest X) :
    x*((9*d-104)*x^2+(d^2-21*d+1)) = 0 := by
  have a := full_polynomial (Finset.mem_sdiff.mp h).2
  have b := (g x).mp h
  unfold cut4 at b
  linear_combination a - x*(x^4-4*x^2+21-d)*b

variable {a b x y z : F}

theorem divided (n : x ≠ y) (p : x*(a*x^2+b) = 0) (q : y*(a*y^2+b) = 0) :
    a*(x^2+x*y+y^2)+b = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr n)
  linear_combination p - q

theorem difference (n : y ≠ z) (p : a*(x^2+x*y+y^2)+b = 0)
    (q : a*(x^2+x*z+z^2)+b = 0) : a*(x+y+z) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr n)
  linear_combination p - q

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
