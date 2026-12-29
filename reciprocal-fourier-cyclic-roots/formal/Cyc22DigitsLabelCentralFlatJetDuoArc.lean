module

public import Cyc22DigitsLabelCentralFlatJetDuoPoly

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

/-- The unsigned pair sum is r, its raw square and cube
sums are a and w. The next site is the variable x. -/
abbrev squareArc (r a : F) := qArc (a-4*r^2) (-8*r) (-3)
/-- Cubic arc with coefficients translated by the chosen displacement. -/
abbrev cubeArc (r a w : F) := uArc (w-r*a-r^3) (-a-3*r^2) (-4*r) (-1)

theorem square_center (z : Labels) :
    sqr z = pw z 2-4*(total z)^2 := by
  calc
    _ = pw z 2+(-2*4+3*4^2)*(total z)^2 := by unfold sqr pw centred mean total; ring
    _ = _ := by rw [show (-2 : F)*4+3*4^2 = -4 by decide]; ring

theorem cube_center (z : Labels) :
    cub z = pw z 3-total z*pw z 2-(total z)^3 := by
  calc
    _ = pw z 3+(-3*4)*total z*pw z 2+(3*4^2-3*4^3)*(total z)^3 := by
      unfold cub pw centred mean total
      ring
    _ = _ := by
      rw [show (-3 : F)*4 = -1 by decide,show (3 : F)*4^2-3*4^3 = -1 by decide]
      ring

theorem square_arc (u v x : F) :
    sqr ![u,v,x] = squareArc (u+v) (u^2+v^2) x := by
  rw [square_center]
  simp [pw,total,squareArc,qArc]
  ring

theorem cube_arc (u v x : F) :
    cub ![u,v,x] = cubeArc (u+v) (u^2+v^2) (u^3+v^3) x := by
  rw [cube_center]
  simp [pw,total,cubeArc,uArc]
  ring

theorem square_weight (r a : F) : aperture (squareArc r a) = -3 :=
  arc_two _ _ _

theorem cube_weight (r a w : F) : aperture (cubeArc r a w) = -4*r :=
  arc_three _ _ _ _

theorem arc_times (s r a : F) :
    aperture (fun x => (s+x)*squareArc r a x) = -3*s-8*r := by
  rw [squareArc,arc_first]
  ring

theorem cube_times (s r a w : F) :
    aperture (fun x => (s+x)*cubeArc r a w x) = -4*s*r-a-3*r^2-3 := by
  rw [cubeArc,arc_linear]
  ring

theorem arc_times_two (s r a : F) :
    aperture (fun x => (s+x)^2*squareArc r a x) =
      -3*s^2-16*s*r+a-4*r^2-9 := by
  rw [squareArc,arc_squared]
  ring

theorem arcs_pair (r s a d : F) :
    aperture (fun x => squareArc r a x*squareArc s d x) =
      -3*(a+d)+12*(r^2+s^2)+64*r*s+27 := by
  rw [squareArc,squareArc,arc_product]
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
