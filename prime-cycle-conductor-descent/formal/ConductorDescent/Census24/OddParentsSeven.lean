module

public import ConductorDescent.Census24.OddSuggest
public import ConductorDescent.Census24.OddSeven

/-!
# Two-column records at multiplier 7
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridSeven

open Grid

/-- One evaluation of the comparison on the odd columns. -/
@[expose]
def sample : Parameters := ⟨99999971,16744425,96962850⟩

theorem good : sample.Good 7 := by decide +kernel

/-- Parameters for the refinements at four and eight columns. -/
@[expose]
def schedule : Schedule := ⟨7,281,9,4,280,228,60,true⟩

/-- Common multipliers allowed when selecting the records. -/
@[expose]
def scales : List ℕ := [1]

/-- Proposed rows with opposite histories. -/
@[expose]
noncomputable def rows : List ℕ :=
  eval% ((delta% suggest) ((delta% tagged) 7 281 4 9)
    7 99999971 16744425 96962850 (delta% scales)
    ((delta% outputs) (delta% plan7)))

/-- Coverage of one comparison by these rows. -/
@[expose]
noncomputable def kept : Keep := retain 7 36 rows scales

end Parity.GridSeven

end ConductorDescent.Census24.OddLabels
