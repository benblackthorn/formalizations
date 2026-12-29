module

public import Cyc22SquareTwoLayers

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

/-- U,V are the two actual original mask labels. The partition
tests both the transpose and ordinary nulls, not an orbit count.
On a rank-ten 11×11 square the null lines are unique. -/
@[expose] def fullSupport (q : ℂ) (p : Cell) : Prop :=
  ∃ h w : Site → ℂ,
    (∀ i, h i ≠ 0 ↔ i∈p.1) ∧
    (∀ j, w j ≠ 0 ↔ j∈p.2) ∧
    (∀ j, (∑ i : Site, h i * q^(i.val*j.val)) ≠ 0 ↔ j∉p.2) ∧
    (∀ i, (∑ j : Site, w j * q^(i.val*j.val)) ≠ 0 ↔ i∉p.1)

/-- Width-eleven losses with full support. -/
@[expose] noncomputable def moving (q : ℂ) : Finset Cell :=
  (losses q 11).filter (fun p => fullSupport q p)

/-- Width-eleven losses without full support. -/
@[expose] noncomputable def stationary (q : ℂ) : Finset Cell :=
  (losses q 11).filter (fun p => ¬fullSupport q p)

end Regular

end Grading

end Cyc22.Rect
