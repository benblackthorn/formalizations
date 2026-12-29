module

public import Cyc22PaleyEightNoSpareTwoFirst

public section

open Cyc22.Eleven.Fixture.Transport.Cover.Moment renaming h1 → twoS₁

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

variable {x y : Quartet} {h a b c d t : F}

theorem gap_two (zx : mean (slots x) = 0) (zy : mean (slots y) = 0)
    (h t a b c : F) :
    4*gap x y h t 2 a b c = 7*(qX x-qX y)*degreeTwo (h^2) t a b c := by
  rw [gap_mix zx zy,ThreeCut.mix2,ThreeCut.mix2,degreeTwo,← read_q,← read_q]
  unfold qX
  ring

theorem three_two (H a b c t : F) :
    SumThree (degreeTwo H t) a b c t = delta a b c * (6*twoS₁ a b c-10*t) := by
  unfold SumThree weightAt degreeTwo pairQ delta SevenOne.vand twoS₁
  ring

theorem Balance.second (f : Balance x y h a b c t) (u : distinct3 a b c)
    (zx : mean (slots x) = 0) (zy : mean (slots y) = 0) :
    (qX x-qX y)*(6*twoS₁ a b c-10*t) = 0 := by
  have e := f.weighted (by decide : 2 ≤ 6) 4 _
    (degreeTwo (h^2) t) (gap_two zx zy h t)
  rw [three_two] at e
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (7:F) ≠ 0) (delta_ne u))
  linear_combination e

/-- Two triples on the same four outer keys and the same exceptional key.
We deliberately keep the common first two positions. -/
structure Probes (x y : Quartet) (h a b c d t : F) : Prop where
  left : distinct3 a b c
  right : distinct3 a b d
  cd : c ≠ d
  lhs : Balance x y h a b c t
  rhs : Balance x y h a b d t

theorem Probes.second (f : Probes x y h a b c d t)
    (zx : mean (slots x) = 0) (zy : mean (slots y) = 0) : qX x = qX y := by
  have l := f.lhs.second f.left zx zy
  have r := f.rhs.second f.right zx zy
  unfold twoS₁ at l r
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (6:F) ≠ 0) (sub_ne_zero.mpr f.cd))
  linear_combination l - r

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
