module

public import Cyc22DigitsLabelCentralFlatJetDuoAperture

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

/-- Quadratic polynomial evaluated from three coefficients. -/
abbrev qArc (a b c : F) (x : F) := a+b*x+c*x^2
/-- Cubic polynomial evaluated from four coefficients. -/
abbrev uArc (a b c d : F) (x : F) := a+b*x+c*x^2+d*x^3

theorem arc_two (a b c : F) : aperture (qArc a b c) = c := by
  simpa only [qArc,zero_mul,mul_zero,add_zero] using aperture_eval a b c 0 0

theorem arc_three (a b c d : F) : aperture (uArc a b c d) = c := by
  simpa only [uArc,zero_mul,mul_zero,add_zero] using aperture_eval a b c d 0

theorem arc_product (a b c d e f : F) :
    aperture (fun x => qArc a b c x*qArc d e f x) = a*f+b*e+c*d+3*(c*f) := by
  refine Eq.trans ?_ (aperture_eval (a*d) (a*e+b*d) (a*f+b*e+c*d) (b*f+c*e) (c*f))
  apply congrArg aperture
  funext x
  unfold qArc
  ring

theorem arc_linear (s a b c d : F) :
    aperture (fun x => (s+x)*uArc a b c d x) = s*c+b+3*d := by
  refine Eq.trans ?_ (aperture_eval (s*a) (s*b+a) (s*c+b) (s*d+c) d)
  apply congrArg aperture
  funext x
  unfold uArc
  ring

theorem arc_squared (s a b c : F) :
    aperture (fun x => (s+x)^2*qArc a b c x) = s^2*c+2*s*b+a+3*c := by
  have e (x : F) : (s+x)^2 = qArc (s^2) (2*s) 1 x := by unfold qArc; ring
  simp only [e,arc_product,one_mul]

theorem arc_first (s a b c : F) :
    aperture (fun x => (s+x)*qArc a b c x) = s*c+b := by
  simpa only [uArc,qArc,zero_mul,mul_zero,add_zero] using arc_linear s a b c 0

theorem arc_powers (s : F) :
    aperture (fun x => (s+x)^2) = 1 ∧ aperture (fun x => (s+x)^3) = 3*s ∧
    aperture (fun x => (s+x)^4) = 6*s^2+3 := by
  have h₂ (x : F) : (s+x)^2 = qArc (s^2) (2*s) 1 x := by unfold qArc; ring
  have h₃ (x : F) : (s+x)^3 = uArc (s^3) (3*s^2) (3*s) 1 x := by unfold uArc; ring
  have h₄ (x : F) : (s+x)^4 = s^4+4*s^3*x+6*s^2*x^2+4*s*x^3+1*x^4 := by ring
  simp only [h₂,h₃,h₄,arc_two,arc_three,aperture_eval,mul_one,and_self]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
