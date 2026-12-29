module

public import Cyc22EraseFiveGuard00
public import Cyc22EraseFiveGuard01
public import Cyc22EraseFiveGuard02
public import Cyc22EraseFiveGuard03
public import Cyc22EraseFiveGuard04
public import Cyc22EraseDihedralMaps

public section

/- The selected labels in the manuscript case notes are wider rows and narrower
   columns. Go back to them by the dual solve at the very same q. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
open scoped BigOperators Classical

theorem choices : ∀ i : Index,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

theorem all_marks (i : Index) : ∀ k, At i k := by
  rcases choices i with rfl|rfl|rfl|rfl|rfl
  · exact Guard00.all_rows
  · exact Guard01.all_rows
  · exact Guard02.all_rows
  · exact Guard03.all_rows
  · exact Guard04.all_rows

theorem radial (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22) :
    Radial q (A i) (V i) := by
  rcases choices i with rfl|rfl|rfl|rfl|rfl
  · exact Guard00.result q hq
  · exact Guard01.result q hq
  · exact Guard02.result q hq
  · exact Guard03.result q hq
  · exact Guard04.result q hq

theorem both (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22) :
    Live q (V i) (A i) ∧ Radial q (V i) (A i) := by
  have live := Dihedral.at_rows hq (sizes i).1 (sizes i).2 (lines hq i (all_marks i))
  exact Dihedral.swap_valid hq live (radial i q hq)

theorem original (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22) :
    Radial q (V i) (A i) := (both i q hq).2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
end
