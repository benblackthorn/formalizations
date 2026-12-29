module

public import Cyc22DigitsLabelCentralFlatJetDuoArc
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Second drift expression combining a squared phase with quadratic moments. -/
abbrev driftTwo (s a d D X Z : F) (x : F) :=
  8*(-D*(s+x))^2+(X*squareArc (-s) a x+Z*squareArc s d x)

/-- Third drift expression combining phase and centered moment terms. -/
abbrev driftThree (s a d w j D X Z U V : F) (x : F) :=
  40*(-D*(s+x))^3+15*(-D*(s+x))*(X*squareArc (-s) a x+Z*squareArc s d x)+
    6*(U*cubeArc (-s) a w x-V*cubeArc s d j x)

/-- Fourth test specialized to the drift parameterization. -/
abbrev driftFour (s a d w j D X Z U V : F) (x : F) :=
  fourthTest (-D*(s+x)) (X*squareArc (-s) a x) (Z*squareArc s d x)
    (U*cubeArc (-s) a w x-V*cubeArc s d j x)

theorem bracket_two (s a d D X Z : F) :
    aperture (driftTwo s a d D X Z) = 8*(D^2+X+Z) := by
  calc
    _ = 8*D^2*aperture (fun x => (s+x)^2)+X*aperture (squareArc (-s) a)+
        Z*aperture (squareArc s d) := by
      simp only [aperture,lens,Finset.mul_sum,← Finset.sum_add_distrib,driftTwo]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [(arc_powers s).1,square_weight,square_weight,
      show (-3 : F) = 8 by decide]; ring

theorem bracket_three (s a d w j D X Z U V : F) :
    aperture (driftThree s a d w j D X Z U V) =
      2*s*((U+V)-10*D*X-5*D^3) := by
  calc
    _ = -40*D^3*aperture (fun x => (s+x)^3)-
        15*D*(X*aperture (fun x => (s+x)*squareArc (-s) a x)+
          Z*aperture (fun x => (s+x)*squareArc s d x))+
        6*(U*aperture (cubeArc (-s) a w)-V*aperture (cubeArc s d j)) := by
      simp only [aperture,lens,Finset.mul_sum,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib,driftThree]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 2*s*((U+V)-10*D*X-5*D^3)+
        11*s*(-10*D^3-5*D*X+15*D*Z+2*U+2*V) := by
      rw [(arc_powers s).2.1,arc_times,arc_times,cube_weight,cube_weight]
      ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,zero_mul,add_zero]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
