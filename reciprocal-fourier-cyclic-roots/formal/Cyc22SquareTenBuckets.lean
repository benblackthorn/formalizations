module

public import Cyc22SquareTenOrdered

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

namespace Decade

/-- The ordered entry is retained, not replaced by a cardinal assumption. -/
@[expose] noncomputable def bucket (q : ℂ) (r s v : ℕ) : Finset Cell :=
  (plate q).filter fun p => low p.1 = r ∧ low p.2 = s ∧ shared p.2 = v

theorem bucket_iff (q : ℂ) (r s v : ℕ) (p : Cell) :
    p ∈ bucket q r s v ↔ p ∈ admitted 10 10 ∧
      (block q p.1 p.2).rank = 8 ∧ low p.1 = r ∧ low p.2 = s ∧ shared p.2 = v := by
  rw [bucket, Finset.mem_filter, plate_iff, and_assoc]

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
