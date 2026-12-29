module

public import Cyc22PaleyEightNoSpareTwoAlign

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

theorem gap_three (f : Aligned x y) (h t a b c : F) :
    8*gap x y h t 3 a b c =
      12*(uX x-uX y)*degreeThree (h^2) t a b c := by
  rw [gap_mix f.x0 f.y0,ThreeCut.mix3,ThreeCut.mix3,degreeThree]
  unfold uX
  linear_combination
    4*((datum (slots x)).u-(datum (slots y)).u)*read_u h a b -
    4*((datum (slots x)).u-(datum (slots y)).u)*read_u h c t

theorem Balance.cubic (f : Balance x y h a b c t) (m : Aligned x y) :
    SumThree (degreeThree (h^2) t) a b c t = 0 := by
  have u := f.weighted (by decide : 3 ≤ 6) 8 _
    (degreeThree (h^2) t) (gap_three m h t)
  exact (mul_eq_zero.mp u).resolve_left
    (mul_ne_zero (by decide : (12:F) ≠ 0) (sub_ne_zero.mpr m.different))

/-- Ordered slots matter: the q and u coordinates can come from
different determinants. -/
theorem pair_product (h a b c d : F) :
    32*(datum (pairWord h a b)).q*(datum (pairWord h c d)).u =
      3*(pairQ (h^2) a b * pairU (h^2) c d) := by
  rw [← read_q]
  linear_combination 4*(datum (pairWord h a b)).q*read_u h c d

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
