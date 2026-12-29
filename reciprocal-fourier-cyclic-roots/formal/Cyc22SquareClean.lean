module

public import Cyc22SquareOpening

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

/-- The opposite case is proved pointwise, including empty masks.
No non-Fits or singularity arithmetic is used as an admission test. -/
theorem quiet_rank {q : ℂ} (hq : IsPrimitiveRoot q 22) (p : Cell)
    (h : p ∈ squares) (off : p ∉ paired selected) :
    (block q p.1 p.2).rank=p.1.card := by
  obtain ⟨fit,g⟩ := (squares_read p).mp h
  have c := (fits_order g.le).mp fit
  exact untagged_rank hq _ _ g.le c.1 c.2
    (fun f => off ((has_price p).mpr ⟨g,f⟩))

end Regular

end Grading

end Cyc22.Rect
