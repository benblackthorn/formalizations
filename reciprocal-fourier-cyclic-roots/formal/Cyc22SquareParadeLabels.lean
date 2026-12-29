module

public import Cyc22SquareParadeRemoved

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

/-- Vanishing of the hole sum together with two prescribed column contributions. -/
@[expose] def equations (q : ℂ) (Z H : Finset Key) (g k : Key → ℂ)
    (α β : ℂ) (d : Key → ℂ) : Prop :=
  ∀ z∈Z,(∑ t∈H,d t*W q (-z*t))+α*g z+β*k z=0

/-- Existence of a panel solution with a nonzero leading coefficient pair. -/
@[expose] def admits (q : ℂ) (Z H : Finset Key) (g k : Key → ℂ) : Prop :=
  ∃ α β d,(α≠0 ∨ β≠0) ∧ equations q Z H g k α β d

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
