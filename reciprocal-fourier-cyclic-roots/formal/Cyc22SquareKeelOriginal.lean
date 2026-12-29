module

public import Cyc22SquareValue
public import Cyc22SquareKeelStats

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem statistics : Cover.Reads high shared := by
  intro L _
  exact ⟨(key_stats L).1.trans (Cover.labelMajority_eq L),
    (key_stats L).2.trans (Cover.labelDoubles_eq L)⟩

theorem original_rank (q : ℂ) (p : Cell) :
    Cover.physical q p = (block q p.1 p.2).rank := rfl

theorem raw_filter (q : ℂ) (p : Cell) :
    p ∈ losses q 9 ↔ p.1.card = 9 ∧ p.2.card = 9 ∧ capacity p ∧
      (block q p.1 p.2).rank < 9 := by
  rw [loss_iff, Orbit.block_subFourier]
  constructor
  · rintro ⟨a,b,h,r⟩
    exact ⟨a,b,(fits_order (show p.1.card ≤ p.2.card by omega)).mp h,r⟩
  · rintro ⟨a,b,h,r⟩
    exact ⟨a,b,(fits_order (show p.1.card ≤ p.2.card by omega)).mpr h,r⟩

end Keel

end Regular

end Grading

end Cyc22.Rect
