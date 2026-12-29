module

public import Cyc22PaleyEightNoSpareTwoForms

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

/-- Store the elementary symmetric functions of a single quartet;
the two probes omit different final entries. -/
abbrev E₁ (a b c d : F) := twoS₁ a b c + d
/-- Second symmetric sum after adjoining the fourth residue. -/
abbrev E₂ (a b c d : F) := threeE a b c + d*twoS₁ a b c
/-- Third symmetric sum after adjoining the fourth residue. -/
abbrev E₃ (a b c d : F) := s₃ a b c + d*threeE a b c
/-- Product after adjoining the fourth residue. -/
abbrev E₄ (a b c d : F) := d*s₃ a b c

/-- Monic quartic in alternating elementary symmetric coefficients. -/
abbrev quart (s p j k z : F) := z^4-s*z^3+p*z^2-j*z+k

theorem quart_split (a b c d z : F) :
    quart (E₁ a b c d) (E₂ a b c d) (E₃ a b c d) (E₄ a b c d) z =
      (z-a)*(z-b)*(z-c)*(z-d) := by
  unfold quart E₁ E₂ E₃ E₄ twoS₁ threeE s₃
  ring

/-- Cubic and higher coefficient conditions after deleting a root. -/
structure Omission (H t s p j k r : F) : Prop where
  minor : cubicForm H t (s-r) (p-r*(s-r)) = 0
  major : fifthForm H t (s-r) (p-r*(s-r)) (j-r*(p-r*(s-r))) = 0
  root : quart s p j k r = 0

variable {H t a b c d : F}

theorem Forms.omitAt (g : Forms H t a b c) (d : F) :
    Omission H t (E₁ a b c d) (E₂ a b c d) (E₃ a b c d) (E₄ a b c d) d := by
  refine ⟨?_,?_,?_⟩
  · simpa only [E₁,E₂,add_sub_cancel_right] using g.1
  · simpa only [E₁,E₂,E₃,add_sub_cancel_right] using g.2
  rw [quart_split,sub_self,mul_zero]

theorem Forms.other (g : Forms H t a b d) (c : F) :
    Omission H t (E₁ a b c d) (E₂ a b c d) (E₃ a b c d) (E₄ a b c d) c := by
  have w := g.omitAt c
  have first : E₁ a b d c = E₁ a b c d := by unfold E₁ twoS₁; ring
  have h2 : E₂ a b d c = E₂ a b c d := by unfold E₂ threeE twoS₁; ring
  have third : E₃ a b d c = E₃ a b c d := by unfold E₃ s₃ threeE; ring
  have last : E₄ a b d c = E₄ a b c d := by unfold E₄ s₃; ring
  rwa [first,h2,third,last] at w

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
