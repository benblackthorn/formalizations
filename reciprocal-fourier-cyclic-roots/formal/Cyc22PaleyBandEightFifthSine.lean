module

public import Cyc22PaleyBandEightFifthSkewKeys

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

variable (q : C22ProjectiveRoot) (x : F)

/-- Difference of waves evaluated at opposite residues. -/
@[expose] def oddPart (t : F) := capWave q (t*x) - capWave q (t*(-x))

/-- Sum of waves evaluated at opposite residues. -/
@[expose] def symPart (t : F) := capWave q (t*x) + capWave q (t*(-x))

theorem odd_flip (t : F) : oddPart q x (-t) = -oddPart q x t := by
  unfold oddPart
  rw [show -t*x=t*(-x) by ring,show -t*(-x)=t*x by ring]
  ring

theorem sym_flip (t : F) : symPart q x (-t) = symPart q x t := by
  unfold symPart
  rw [show -t*x=t*(-x) by ring,show -t*(-x)=t*x by ring,add_comm]

theorem odd_zero : oddPart q x 0 = 0 := by simp [oddPart]

theorem odd_mul (a b : F) :
    oddPart q x a * oddPart q x b = symPart q x (a+b) - symPart q x (a-b) := by
  unfold oddPart symPart
  rw [sub_mul,mul_sub,mul_sub]
  simp only [← capWave_add]
  rw [show a*x+b*x=(a+b)*x by ring,show a*x+b*(-x)=(a-b)*x by ring,
    show a*(-x)+b*x=(a-b)*(-x) by ring,show a*(-x)+b*(-x)=(a+b)*(-x) by ring]
  ring

theorem sym_odd (a b : F) :
    symPart q x a * oddPart q x b = oddPart q x (a+b) - oddPart q x (a-b) := by
  unfold oddPart symPart
  rw [add_mul,mul_sub,mul_sub]
  simp only [← capWave_add]
  rw [show a*x+b*x=(a+b)*x by ring,show a*x+b*(-x)=(a-b)*x by ring,
    show a*(-x)+b*x=(a-b)*(-x) by ring,show a*(-x)+b*(-x)=(a+b)*(-x) by ring]
  ring

/-- Product of three shifted odd wave differences. -/
@[expose] def tripleOdd (d t : F) : ℂ :=
  oddPart q x (t-2*d)*oddPart q x (t-d)*oddPart q x (t- -(3*d))

theorem triple_expand (d t : F) :
    tripleOdd q x d t = oddPart q x (3*t) - oddPart q x (t+ -(6*d)) -
      oddPart q x (t+2*d) - oddPart q x (t+4*d) := by
  rw [tripleOdd,odd_mul,sub_mul,sym_odd,sym_odd,
    show t-2*d+(t-d)+(t- -(3*d))=3*t by ring,
    show t-2*d+(t-d)-(t- -(3*d))=t+ -(6*d) by ring,
    show t-2*d-(t-d)+(t- -(3*d))=t+2*d by ring,
    show t-2*d-(t-d)-(t- -(3*d))= -(t+4*d) by ring,odd_flip]
  ring

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
