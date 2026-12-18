module

public import ConductorDescent.Census24.OddSuggest
public import ConductorDescent.Census24.OddThree

/-!
# Two-column records at multiplier 3
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Grid

/-- One evaluation of the comparison on the odd columns. -/
@[expose]
def sample : Parameters := ⟨100000081,83975393,14634803⟩

theorem good : sample.Good 3 := by decide +kernel

/-- Parameters for the refinements at four and eight columns. -/
@[expose]
def schedule : Schedule := ⟨3,241,8,24,240,64,8,true⟩

/-- Common multipliers allowed when selecting the records. -/
@[expose]
def scales : List ℕ := [1,2,4,7,8,11,13,14]

/-- Proposed rows with opposite histories. -/
@[expose]
noncomputable def rows : List ℕ :=
  eval% ((delta% suggest) ((delta% tagged) 3 241 24 8)
    3 100000081 83975393 14634803 (delta% scales)
    ((delta% outputs) (delta% plan3)))

/-- Coverage of one comparison by these rows. -/
@[expose]
noncomputable def kept : Keep := retain 3 32 rows scales

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
