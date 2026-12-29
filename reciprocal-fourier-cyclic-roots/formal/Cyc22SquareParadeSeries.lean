module

public import Cyc22SquareParadeMask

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

theorem eleven_keys (S : Finset Key) : S.card+(Sᶜ).card=11 := by
  have sep : Disjoint S Sᶜ :=
    Finset.disjoint_left.mpr fun x hx h => (Finset.mem_compl.mp h) hx
  have all : S∪Sᶜ=Finset.univ := by
    simp
  rw [←Finset.card_union_of_disjoint sep,all]
  decide

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
