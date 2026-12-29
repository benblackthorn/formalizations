module

public import Cyc22DigitsLabelCentralFlatQuadSevenGauged

import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

theorem curve_scale (u v X Z p : F) :
    (p/4)^2 / 2 + 7*u*X + 7*v*Z =
      (7/16) * ((4*u)*(4*X) + (4*v)*(4*Z) + 15*p^2) := by
  have h₁ : ((4:F)⁻¹)^2*2⁻¹ = (7/16)*15 := by
    have h4 : (4:F)⁻¹ = 3 := by rw [← one_div]; apply (div_eq_iff _).mpr <;> decide
    have h2 : (2:F)⁻¹ = 6 := by rw [← one_div]; apply (div_eq_iff _).mpr <;> decide
    have hd : (7/16:F) = 8 := by apply (div_eq_iff _).mpr <;> decide
    rw [h4,h2,hd]
    decide
  have h₂ : (7/16:F)*16 = 7 := div_mul_cancel₀ _ (by decide)
  calc
    _ = ((4:F)⁻¹)^2*2⁻¹*p^2 + 7*(u*X+v*Z) := by
      simp only [div_eq_mul_inv]
      ring
    _ = (7/16)*15*p^2 + ((7/16:F)*16)*(u*X+v*Z) := by rw [h₁,h₂]
    _ = _ := by ring

theorem Trio.coupled {p r : Series} {x a c y b d : F}
    (hp : Trio p x (x*a) (x*(a^2/2+c))) (hr : Trio r y (y*b) (y*(b^2/2+d))) :
    Trio (p*r) (x*y) (x*y*(a+b)) (x*y*((a+b)^2/2+c+d)) := by
  rw [← scale_pair]
  convert hp.mul hr using 1 <;> ring

variable {Y T D J : Keys} {y t : Quartet}

theorem coupled (f : Frame Y T D J)
    (hy : Separated y) (ht : Separated t)
    (iy : Indexed (slots y) Y) (it : Indexed (slots t) T) (x u : Row F) :
    Trio (gauged y x * gauged (opposite t) u)
      (vand x * vand u)
      (vand x * vand u * (line Y T (mass x) (mass u) / 4))
      (vand x * vand u * ((7/16) *
        curve Y T (mass x) (mass u) (moments x).q (moments u).q)) := by
  have hu := (gauged_jet hy x).coupled (gauged_jet (opposite_ok ht) u)
  rw [opposite_slots,datum_neg,mean_neg] at hu
  have h₁ : mass x * mean (slots y) + mass u * -mean (slots t) =
      line Y T (mass x) (mass u) / 4 := by
    rw [mean,mean,iy.mass_eq f.y,it.mass_eq f.t,line]
    ring
  rw [h₁] at hu
  have h₂ : (7/16:F) *
      curve Y T (mass x) (mass u) (moments x).q (moments u).q =
      (line Y T (mass x) (mass u) / 4)^2 / 2 +
      7*(datum (slots y)).q*(datum x).q + 7*(datum (slots t)).q*(datum u).q := by
    rw [curve,← iy.four f.y,← it.four f.t,← four_center x,← four_center u,← curve_scale]
  rw [h₂]
  exact hu

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
