module

public import Cyc22PaleyBandEightTieOffsetCount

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

open BandSeven.Parity

/-- A=L−M and B=L+M, with L=X⁴+aX²−wX+f and
M=sX³−vX²+rX−g. A always belongs to the negative quartet. -/
structure Split (n c : Panel) (s a v w r f g : F) : Prop where
  ns : n.total = s
  na : qa n = a+v
  nb : qb n = -(w+r)
  nc : qc n = f+g
  cs : c.total = -s
  ca : qa c = a-v
  cb : qb c = -(w-r)
  cc : qc c = f-g

theorem halves {n c : Panel} (h : c.total = -n.total) :
    ∃ a v w r f g : F, Split n c n.total a v w r f g := by
  have hm : (11:F) = 0 := by decide
  refine ⟨6*(qa n+qa c),6*(qa n-qa c),-6*(qb n+qb c),-6*(qb n-qb c),
    6*(qc n+qc c),6*(qc n-qc c),rfl,?_,?_,?_,h,?_,?_,?_⟩
  · linear_combination -qa n*hm
  · linear_combination -qb n*hm
  · linear_combination -qc n*hm
  · linear_combination -qa c*hm
  · linear_combination -qb c*hm
  · linear_combination -qc c*hm

/-- Relations obtained from the five leading coefficients. -/
structure TopFive (p b s a v w r f g : F) : Prop where
  six : 2*a = s^2-p
  five : 2*s*v = 2*w+b
  four : 2*f+a^2-2*s*r-v^2 = p^2
  three : -a*w+s*g+v*r = -p*b
  two : 2*a*f+w^2-r^2-2*v*g = b^2-p^3

/-- Residual coefficient equations below the leading terms. -/
structure Residues (s a v w r f g k : F) : Prop where
  cubic : s*k+r = 0
  square : g = s*w-v*k
  line : r*(a+k)-s*f-v*w = 0
  live : -g*(a+k)+v*f ≠ 0

/-- Vanishing cubic Newton expression for the coefficient data. -/
abbrev NewtonZero (p b s a v w r : F) :=
  s^3-3*s*(a+v)+3*(w+r)+p*s-4*b = 0

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
