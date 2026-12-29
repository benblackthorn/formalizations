module

public import Cyc22EraseWideGuard00
public import Cyc22EraseWideGuard01
public import Cyc22EraseWideGuard02
public import Cyc22EraseWideGuard03
public import Cyc22EraseWideGuard04
public import Cyc22EraseWideGuard05
public import Cyc22EraseWideGuard06
public import Cyc22EraseWideGuard07
public import Cyc22EraseWideGuard08
public import Cyc22EraseWideGuard09
public import Cyc22EraseWideGuard10
public import Cyc22EraseWideGuard11
public import Cyc22EraseWideGuard12
public import Cyc22EraseWideGuard13

public section

/- Eleven (4,3) and three transposed (2,3) addresses, ordered as in WideMasks. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide
open scoped BigOperators Classical

theorem choices : ∀ i : Index,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
    i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by decide

theorem radial (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22) :
    Radial q (A i) (V i) := by
  rcases choices i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Guard00.result q hq
  · exact Guard01.result q hq
  · exact Guard02.result q hq
  · exact Guard03.result q hq
  · exact Guard04.result q hq
  · exact Guard05.result q hq
  · exact Guard06.result q hq
  · exact Guard07.result q hq
  · exact Guard08.result q hq
  · exact Guard09.result q hq
  · exact Guard10.result q hq
  · exact Guard11.result q hq
  · exact Guard12.result q hq
  · exact Guard13.result q hq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide
end
