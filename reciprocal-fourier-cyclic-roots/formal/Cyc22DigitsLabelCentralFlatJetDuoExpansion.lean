module

public import Cyc22DigitsLabelCentralFlatJetDuoForced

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem left_portion (Q x : F) :
    portion Q 1 (-1) x = a0 Q+a2 Q*x^2 := by
  unfold portion squareArc qArc a0 a2
  ring

theorem right_portion (h k Z x : F) :
    portion Z h k x = b0 Z (h+k) (h*k)+b1 Z (h+k)*x+b2 Z*x^2 := by
  unfold portion squareArc qArc b0 b1 b2
  ring

theorem unfold_hinge (Q Z r p x : F) :
    hinge (a0 Q+a2 Q*x^2) (b0 Z r p+b1 Z r*x+b2 Z*x^2) =
    l0 Q Z r p+l1 Q Z r p*x+l2 Q Z r p*x^2+l3 Q Z r*x^3+l4 Q Z*x^4 := by
  unfold l0 l1 l2 l3 l4 hinge
  ring

theorem second_expand (y t : Labels) (h k : F) :
    quad y t 1 (-1) h k = fun x =>
      quad y t 1 (-1) h k 0+(-8*sqr t*(h+k))*x+
      (-3*(sqr y+sqr t))*x^2+0*x^3+0*x^4 := by
  funext x
  simp only [quad,left_portion]
  simp only [right_portion]
  unfold a2 b1 b2
  ring

theorem third_expand (y t : Labels) (h k : F) :
    skew y t 1 (-1) h k = fun x =>
      skew y t 1 (-1) h k 0+(-(2*cub y+cub t*(-4*(h+k)^2+2*(h*k))))*x+
      (4*cub t*(h+k))*x^2+(cub t-cub y)*x^3+0*x^4 := by
  funext x
  unfold skew third cubeArc uArc
  ring

theorem fourth_expand (y t : Labels) (h k : F) :
    quart y t 1 (-1) h k = fun x =>
      l0 (sqr y) (sqr t) (h+k) (h*k)+l1 (sqr y) (sqr t) (h+k) (h*k)*x+
      l2 (sqr y) (sqr t) (h+k) (h*k)*x^2+l3 (sqr y) (sqr t) (h+k)*x^3+
      l4 (sqr y) (sqr t)*x^4 := by
  funext x
  rw [quart,left_portion,right_portion,unfold_hinge]

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
