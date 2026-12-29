module

public import Cyc22PaleyEightNoSpareFourQuartic

import Mathlib.Data.ZMod.Basic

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

namespace FourCut

open FiveCut

theorem spine_mean (x : F) : mean (border spine x) = 3*x := by
  have e : mass (border spine x) = 0+1+(-1)+x := by
    rw [mass,Fin.sum_univ_four]; rfl
  rw [Seven.Exterior.mean,e,div_eq_mul_inv,show (4:F)⁻¹ = 3 from
    inv_eq_of_mul_eq_one_right (by decide)]
  ring

theorem spine_centered (x : F) :
    centered (border spine x) = ![-3*x,1-3*x,-1-3*x,-2*x] := by
  funext i
  rw [centered,spine_mean]
  fin_cases i
  · change 0-3*x = -3*x
    ring
  · rfl
  · rfl
  change x-3*x = -2*x
  ring

theorem spine_q (x : F) : (datum (border spine x)).q = 2+9*x^2 := by
  rw [datum,spine_centered]
  simp only [Fin.sum_univ_four]
  change (-3*x)^2+(1-3*x)^2+(-1-3*x)^2+(-2*x)^2 = _
  linear_combination 2*x^2*(by decide : (11:F) = 0)

theorem spine_u (x : F) : (datum (border spine x)).u = -x^3-7*x := by
  rw [datum,spine_centered]
  simp only [Fin.sum_univ_four]
  change (-3*x)^3+(1-3*x)^3+(-1-3*x)^3+(-2*x)^3 = _
  linear_combination (-8*x^3-x)*(by decide : (11:F) = 0)

theorem spine_e (x : F) : (datum (border spine x)).e = 5*x^2-x^4 := by
  rw [datum,spine_centered]
  simp only [Fin.prod_univ_four]
  change (-3*x)*(1-3*x)*(-1-3*x)*(-2*x) = _
  linear_combination (5*x^4-x^2)*(by decide : (11:F) = 0)

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
