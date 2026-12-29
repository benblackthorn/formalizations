module

public import Cyc22PaleyEightNoSpareTwoTools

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

theorem gap_one (x y : Quartet) (h t a b c : F) :
    1*gap x y h t 1 a b c =
      (mean (slots x)-mean (slots y))*degreeOne t a b c := by
  rw [gap,Polynomial.mul_coeff_one (script x h a b) (script y h c t),
    Polynomial.mul_coeff_one (script y h a b) (script x h c t)]
  simp only [script,term1,term0,one_mul,mul_one,degreeOne]
  ring

theorem three_one (a b c t : F) :
    SumThree (degreeOne t) a b c t = 2*delta a b c := by
  unfold SumThree weightAt degreeOne delta SevenOne.vand
  ring

theorem Balance.first (f : Balance x y h a b c t) (u : distinct3 a b c) :
    mean (slots x) = mean (slots y) := by
  have g := f.weighted (by decide : 1 ≤ 6) 1 _ (degreeOne t) (gap_one x y h t)
  rw [three_one] at g
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right
    (mul_ne_zero (by decide : (2:F) ≠ 0) (delta_ne u)))

/-- Quadratic centered moment of the first quartet argument. -/
abbrev qX (x : Quartet) := (datum (slots x)).q
/-- Cubic centered moment of the first quartet argument. -/
abbrev uX (x : Quartet) := (datum (slots x)).u

/-- The phase is zero only *after* the signed first coefficient has
identified the two means. -/
theorem gap_mix (zx : mean (slots x) = 0) (zy : mean (slots y) = 0)
    (h t : F) (n : ℕ) (a b c : F) :
    gap x y h t n a b c =
      ThreeCut.mix (datum (slots x)) (datum (slots y))
        (datum (pairWord h a b)) (datum (pairWord h c t)) n -
      ThreeCut.mix (datum (slots y)) (datum (slots x))
        (datum (pairWord h a b)) (datum (pairWord h c t)) n := by
  simp only [gap,script,termAt,zx,zy,mul_zero,ThreeCut.zero_exp,one_mul,ThreeCut.mix]

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
