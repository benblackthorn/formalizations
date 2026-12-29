module

public import Cyc22PaleyEightNoSpareFourSlopeTerms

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

variable {b c d e f : F}

/-- The would-be constant term of the common cubic must vanish. -/
theorem Terms.zero_constant (z : Terms b c d e f) : c = 0 := by
  have a : (6*b-2)*c = 0 := by
    have i := z.ninth
    have j := z.eighth
    have k := z.sixth
    simp only [s₃,s₅,s₆] at i j k
    linear_combination k + 2*c*i - (2*b-1)*j
  have l : (9*b^2-10*b+3)*c = 0 := by
    have i := z.ninth
    have j := z.eighth
    have k := z.seventh
    have t := z.fourth
    simp only [s₁,s₃,s₄,s₅,s₆] at i j k t
    linear_combination t - (2*c-2*b*c)*i - (b^2-2*b+2*d)*j -
      c*k + c*(2*b-1)*i
  apply mul_left_cancel₀ (by decide : (4:F) ≠ 0)
  linear_combination 6*l - (9*b-7)*a

/-- The remaining square and cube tests in u=−e. -/
structure Tail (b d u : F) : Prop where
  define_u : 2*b = u+1
  level : 8*d = 3*u^2+2*u+3
  cube : -b^2+2*b*d = u^3
  square : d^2 = u^4

theorem Terms.tail (z : Terms b 0 d e f) : Tail b d (-e) := by
  have i := z.ninth
  have j := z.seventh
  have k := z.fifth
  have l := z.third
  simp only [s₀,AdjFold.TwoDouble.holes,s₂,s₃,s₄,s₅,s₆] at i j k l
  have p : b^2-2*b+2*d = e^2 := by linear_combination j - e*i
  have c : -b^2+2*b*d = (-e)^3 := by linear_combination k - e*p
  refine ⟨by linear_combination i,?_,c,?_⟩
  · linear_combination 4*p - (2*b-e-3)*i
  linear_combination l - e*c

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
