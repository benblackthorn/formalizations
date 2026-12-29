module

public import Cyc22PaleyBandEightFifthLine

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

variable (q : C22ProjectiveRoot) (x d : F)

/-- Sum of three waves giving the inclined-line amplitude. -/
@[expose] def amplitude :=
  capWave q (-(6*d)*x) + capWave q (2*d*x) + capWave q (4*d*x)

/-- Four-site signal with amplitudes evaluated at opposite frequencies. -/
@[expose] def skewLine : Signal :=
  fourLine x (amplitude q x d) (amplitude q (-x) d)

theorem skew_ft (t : F) : ft q (skewLine q x d) t = tripleOdd q x d t := by
  rw [skewLine,line_ft,triple_expand]
  simp only [amplitude,oddPart,add_mul,capWave_add]
  ring

theorem skew_zeros : Zeros (hollow d) (ft q (skewLine q x d)) := by
  intro t ht
  rw [skew_ft,tripleOdd]
  rcases hollow_mem.mp ht with rfl|rfl|rfl <;> simp only [sub_self,odd_zero,mul_zero,zero_mul]

theorem six_flip : 6*d = -(5*d) := by
  have char11 : (11 : F) = 0 := by decide
  linear_combination d*char11

theorem seven_flip : 7*d = -(4*d) := by
  have char11 : (11 : F) = 0 := by decide
  linear_combination d*char11

theorem odd_bracket :
    oddPart q x (2*d)*oddPart q x (3*d) -
      oddPart q x (3*d)*oddPart q x (4*d) - oddPart q x d*oddPart q x (5*d) = 0 := by
  rw [odd_mul,odd_mul,odd_mul,
    show 2*d+3*d=5*d by ring,show 2*d-3*d= -d by ring,
    show 3*d+4*d=7*d by ring,show 3*d-4*d= -d by ring,
    show d+5*d=6*d by ring,show d-5*d= -(4*d) by ring,
    six_flip,seven_flip,sym_flip q x (5*d)]
  ring

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
