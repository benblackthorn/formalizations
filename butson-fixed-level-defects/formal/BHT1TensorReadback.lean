module

public import BHT1TensorStatement
public import BHT1TensorIndex
public import BHT1TensorCoordinates

public section

namespace BHT1TensorStatement.Solution

open Butson.TensorScale
open Butson.LinearDephase (anchored)
open Butson.SheetMeasure.Moments (tensor)
open BHP3Rect.Numbered (rows)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {K : Type} [Field K]

omit [Nonempty I] in
theorem same_conclusions {G : Type*} [Group G] (C : Subgroup G)
    (H : Matrix I I ℂ) (c g : ℕ) :
    Conclusions C H c g ↔ Literal.Conclusions C H c g := by
  simp only [Conclusions, Indexed, Sharp, same_full, same_primed]; exact Iff.rfl

end BHT1TensorStatement.Solution
