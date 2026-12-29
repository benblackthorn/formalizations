module

import Cyc22RestNonsquare
public import Cyc22PaleyBandSevenSingleInterp

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → tenth

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- These are the actual coefficients after normalizing the nonzero first
sum to one. In the first equation the linear term b must remain. -/
structure Edges (a b c : F) : Prop where
  four : 2*(b-c) - (a-1)^2 - b = 0
  three : 2*(a-1)*(b-a) - (b-c) = 0
  two : (2*a-1)*(b-c) - (b-a)^2 = 0
  one : b*(1-a)+(b-c)*(2*a-1-2*b) = 0
  top : 1 - c*(a-2*b+c) = 0

/-- Monic quintic with fourth and third coefficients negative one and one. -/
@[expose] def primary (a b c x : F) : F :=
  x^5-x^4+x^3-a*x^2+b*x-c

/-- Companion quintic with coefficients obtained from the primary parameters. -/
@[expose] def opposite (a b c x : F) : F :=
  x^5+x^4+(a-1)*x^2+(2*a-1-b)*x+(a-2*b+c)

theorem edges {S : Keys} (hs : S.card = 5) (h₀ : 0 ∉ S) {a b c : F}
    (h : ∀ x ∈ S, primary a b c x = 0) : Edges a b c := by
  obtain ⟨h₄,h₃,h₂,h₁,hc⟩ := quartic_zero hs
    (2*(b-c) - (a-1)^2 - b) (2*(a-1)*(b-a) - (b-c))
    ((2*a-1)*(b-c) - (b-a)^2) (b*(1-a)+(b-c)*(2*a-1-2*b)) (1-c*(a-2*b+c))
    (by
      intro x hx
      have hn : x ≠ 0 := fun he => h₀ (he ▸ hx)
      have hp := h x hx
      unfold primary at hp
      linear_combination
        (x^5+x^4+(a-1)*x^2+(2*a-1-b)*x+(a-2*b+c))*hp - tenth hn)
  exact ⟨h₄,h₃,h₂,h₁,hc⟩

theorem product (a b c x : F) (h : Edges a b c) :
    primary a b c x * opposite a b c x = x^10-1 := by
  unfold primary opposite
  linear_combination x^4*h.four + x^3*h.three + x^2*h.two + x*h.one + h.top

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
