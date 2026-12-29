module

public import Cyc22EraseTripleGuard0
public import Cyc22EraseTripleGuard1
public import Cyc22EraseTripleGuard2
public import Cyc22EraseTripleGuard3
public import Cyc22EraseTripleGuard4
public import Cyc22EraseTripleGuard5
public import Cyc22EraseTripleGuard6
public import Cyc22EraseTripleGuard7

public section

/- Exactly the eight ordered signed dyads, not an assertion that all Live points
   can be put into these normalizations. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
open scoped BigOperators Classical

theorem choices : ∀ i : Index, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  decide

theorem radial (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22) :
    Radial q (A i) (V i) := by
  rcases choices i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Guard0.result q hq
  · exact Guard1.result q hq
  · exact Guard2.result q hq
  · exact Guard3.result q hq
  · exact Guard4.result q hq
  · exact Guard5.result q hq
  · exact Guard6.result q hq
  · exact Guard7.result q hq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
end
