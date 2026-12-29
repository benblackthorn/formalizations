module

public import Cyc22DigitsLabelCentralFlatJetDuoSecond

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

theorem bracket_power (s : F) :
    160*aperture (fun x => (s+x)^4) = 3*s^2+7 := by
  rw [(arc_powers s).2.2]
  calc
    _ = 3*s^2+7+11*(87*s^2+43) := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,add_zero]

theorem bracket_pure (s a : F) :
    6*aperture (fun x => squareArc s a x*squareArc s a x) = 8*(a+1) := by
  rw [arcs_pair]
  calc
    _ = 8*(a+1)+11*(-4*a+48*s^2+14) := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,add_zero]

theorem bracket_pair (s a d : F) (ha : a+d = 10) :
    15*aperture (fun x => squareArc (-s) a x*squareArc s d x) = 10+5*s^2 := by
  rw [arcs_pair,ha]
  calc
    _ = 10+5*s^2+11*(-5-55*s^2) := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,add_zero]

theorem bracket_square_left (s a : F) :
    120*aperture (fun x => (s+x)^2*squareArc (-s) a x) = -(a+2+9*s^2) := by
  rw [arc_times_two]
  calc
    _ = -(a+2+9*s^2)+11*(11*a+99*s^2-98) := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,add_zero]

theorem bracket_square_right (s d : F) :
    120*aperture (fun x => (s+x)^2*squareArc s d x) = -(d+2-s^2) := by
  rw [arc_times_two]
  calc
    _ = -(d+2-s^2)+11*(11*d-251*s^2-98) := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,add_zero]

theorem bracket_cube_left (s a w : F) :
    -96*aperture (fun x => (s+x)*cubeArc (-s) a w x) = 3*(-a+s^2+8) := by
  rw [cube_times]
  calc
    _ = 3*(-a+s^2+8)+11*(9*a-9*s^2+24) := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,add_zero]

theorem bracket_cube_right (s d j : F) :
    96*aperture (fun x => (s+x)*cubeArc s d j x) = -3*(-d+4*s^2+8) := by
  rw [cube_times]
  calc
    _ = -3*(-d+4*s^2+8)+11*(-9*d-60*s^2-24) := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,add_zero]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
