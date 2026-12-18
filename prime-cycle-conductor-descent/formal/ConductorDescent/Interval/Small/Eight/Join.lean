module

public import ConductorDescent.Interval.Small.Eight.Check

/-!
# Joining adjacent ranges of exponent lists
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

/-- Keep the endpoints visible when two adjacent blocks are joined. -/
structure Scanned (i n : ℕ) : Prop where
  checked : run i n = true

theorem joinBlocks {i n k : ℕ} (a : Scanned i n) (b : Scanned (i+n) k) :
    Scanned i (n+k) := by
  constructor
  have f := a.checked
  have g := b.checked
  unfold run at *
  rwa [← List.range'_append_1, List.all_append, f, Bool.true_and]

end ConductorDescent.Interval.Small.EightSites
