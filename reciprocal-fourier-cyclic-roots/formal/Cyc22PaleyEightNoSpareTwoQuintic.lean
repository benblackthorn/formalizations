module

public import Cyc22PaleyEightNoSpareTwoCubic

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

namespace TwoCut

open FiveCut FourCut

variable {x y : Quartet} {h a b c t : F}

/-- The two products with indices (3,2) and (2,3) have opposite
orientations. In particular there is a plus sign on U(a,b)Q(c,t). -/
theorem gap_five (f : Aligned x y) (h t a b c : F) :
    32*gap x y h t 5 a b c =
      3*qX x*(uX x-uX y)*degreeFive (h^2) t a b c := by
  have m := f.same
  unfold qX at m
  rw [gap_mix f.x0 f.y0,ThreeCut.mix5,ThreeCut.mix5,← m,degreeFive]
  unfold qX uX
  linear_combination
    9*(datum (slots x)).q*((datum (slots x)).u-(datum (slots y)).u)*
      (pair_product h a b a b - pair_product h c t c t) +
    28*(datum (slots x)).q*((datum (slots x)).u-(datum (slots y)).u)*
      (pair_product h c t a b - pair_product h a b c t)

theorem Balance.quintic (f : Balance x y h a b c t) (m : Aligned x y) :
    SumThree (degreeFive (h^2) t) a b c t = 0 := by
  have u := f.weighted (by decide : 5 ≤ 6) 32 _
    (degreeFive (h^2) t) (gap_five m h t)
  exact (mul_eq_zero.mp u).resolve_left (mul_ne_zero
    (mul_ne_zero (by decide : (3:F) ≠ 0) m.unit) (sub_ne_zero.mpr m.different))

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
