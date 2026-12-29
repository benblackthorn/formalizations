module

public import Cyc22PaleyEightNoSpareTwoQuintic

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

/-- Symmetric expression arising from the cubic coefficient test. -/
abbrev cubicForm (H t S P : F) := 2*S^2-2*P-4*S*t-8*H

/-- Symmetric expression arising from the fifth coefficient test. -/
abbrev fifthForm (H t S P J : F) :=
  54*S^4 - 162*S^2*P - 144*S^3*t + 222*P^2 - 263*S*J + 211*S*P*t +
  203*S^2*t^2 + 376*S^2*H + 493*J*t - 203*P*t^2 + 296*P*H - 336*S*t^3 -
  1040*S*t*H + 77*t^4 - 1120*t^2*H - 2368*H^2

/-- First signed expansion, with the same Vandermonde orientation
as in the nonzero divisor. -/
theorem three_expand (H a b c t : F) :
    SumThree (degreeThree H t) a b c t =
    delta a b c * cubicForm H t (twoS₁ a b c) (threeE a b c) := by
  unfold SumThree degreeThree pairU weightAt delta SevenOne.vand cubicForm twoS₁ threeE
  ring

set_option maxHeartbeats 2400000 in
theorem five_expand (H a b c t : F) :
    SumThree (degreeFive H t) a b c t =
    delta a b c * fifthForm H t (twoS₁ a b c) (threeE a b c) (s₃ a b c) := by
  unfold SumThree degreeFive pairU pairQ weightAt delta SevenOne.vand fifthForm twoS₁ threeE s₃
  ring

/-- Joint vanishing of the cubic and fifth forms for a triple. -/
abbrev Forms (H t a b c : F) :=
  cubicForm H t (twoS₁ a b c) (threeE a b c) = 0 ∧
  fifthForm H t (twoS₁ a b c) (threeE a b c) (s₃ a b c) = 0

theorem Balance.forms {x y : Quartet} {h a b c t : F}
    (g : Balance x y h a b c t) (m : Aligned x y) (n : distinct3 a b c) :
    Forms (h^2) t a b c := by
  have u := g.cubic m
  have v := g.quintic m
  rw [three_expand] at u
  rw [five_expand] at v
  exact ⟨(mul_eq_zero.mp u).resolve_left (delta_ne n),
    (mul_eq_zero.mp v).resolve_left (delta_ne n)⟩

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
