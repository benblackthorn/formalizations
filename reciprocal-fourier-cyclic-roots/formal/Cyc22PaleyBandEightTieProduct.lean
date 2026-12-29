module

public import Cyc22PaleyBandEightTieFrame
import Mathlib.Algebra.Polynomial.Coeff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial

open BandSeven.Parity

/-- Monic octic with vanishing seventh-degree coefficient. -/
@[expose] def octic (i j l m n o t : F) : F[X] :=
  X^8 + C i*X^6 + C j*X^5 + C l*X^4 + C m*X^3 + C n*X^2 + C o*X + C t

theorem joint_octic {n c : Panel} {s a v w r f g : F}
    (d : Split n c s a v w r f g) :
    marker n.points * marker c.points =
      octic (2*a-s^2) (2*s*v-2*w) (2*f+a^2-2*s*r-v^2) (2*(-a*w+s*g+v*r))
        (2*a*f+w^2-r^2-2*v*g) (2*r*g-2*w*f) (f^2-g^2) := by
  rw [marker_four,marker_four,d.ns,d.na,d.nb,d.nc,d.cs,d.ca,d.cb,d.cc]
  simp only [octic,poly4,map_add,map_sub,map_pow,map_mul,map_neg,map_ofNat]
  ring

/-- Degree-eleven expansion combining the octic and cubic coefficients. -/
@[expose] def upperExpansion (p b i j l m n o t : F) : F[X] :=
  X^11 + C (i+p)*X^9 + C (j-b)*X^8 + C (l+p*i)*X^7 +
    C (m+p*j-b*i)*X^6 + C (n+p*l-b*j)*X^5 +
    C (o+p*m-b*l)*X^4 + C (t+p*n-b*m)*X^3 +
    C (p*o-b*n)*X^2 + C (p*t-b*o)*X + C (-(b*t))

theorem joint_expand (p b i j l m n o t : F) :
    poly3 p b * octic i j l m n o t = upperExpansion p b i j l m n o t := by
  simp only [octic,poly3,upperExpansion,map_add,map_sub,map_mul,map_neg]
  ring

theorem upper_read {p b i j l m n o t : F}
    (he : poly3 p b * octic i j l m n o t = fieldPoly) :
    i+p = 0 ∧ j-b = 0 ∧ l+p*i = 0 ∧ m+p*j-b*i = 0 ∧ n+p*l-b*j = 0 := by
  rw [joint_expand,upperExpansion,fieldPoly] at he
  have hq (k : ℕ) := congrArg (fun D : F[X] => D.coeff k) he
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [coeff_X_pow,coeff_X,-map_mul,-map_add,-map_sub,-map_neg] using hq 9
  · simpa [coeff_X_pow,coeff_X,-map_mul,-map_add,-map_sub,-map_neg] using hq 8
  · simpa [coeff_X_pow,coeff_X,-map_mul,-map_add,-map_sub,-map_neg] using hq 7
  · simpa [coeff_X_pow,coeff_X,-map_mul,-map_add,-map_sub,-map_neg] using hq 6
  · simpa [coeff_X_pow,coeff_X,-map_mul,-map_add,-map_sub,-map_neg] using hq 5

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
