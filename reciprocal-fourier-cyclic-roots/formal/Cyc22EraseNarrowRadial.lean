module

public import Cyc22EraseNarrowGuard00
public import Cyc22EraseNarrowGuard01
public import Cyc22EraseNarrowGuard10
public import Cyc22EraseNarrowGuard11
public import Cyc22EraseNarrowGuard20
public import Cyc22EraseNarrowGuard21
public import Cyc22EraseNarrowGuard30
public import Cyc22EraseNarrowGuard31
public import Cyc22EraseNarrowGuard40
public import Cyc22EraseNarrowGuard41
public import Cyc22EraseNarrowGuard50
public import Cyc22EraseNarrowGuard51
public import Cyc22EraseNarrowGuard60
public import Cyc22EraseNarrowGuard61

public section

/- No affine, conjugacy, transposition or roster coverage premise is hidden here.
   This theorem concerns exactly the fourteen canonical ordered pairs. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical

theorem choices : ∀ i : Index,
    i = (0,false) ∨ i = (0,true) ∨ i = (1,false) ∨ i = (1,true) ∨ i = (2,false) ∨ i = (2,true) ∨
    i = (3,false) ∨ i = (3,true) ∨ i = (4,false) ∨ i = (4,true) ∨ i = (5,false) ∨ i = (5,true) ∨
    i = (6,false) ∨ i = (6,true) := by decide

theorem radial (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22) :
    Radial q (A i) (V i) := by
  rcases choices i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Guard00.result q hq
  · exact Guard01.result q hq
  · exact Guard10.result q hq
  · exact Guard11.result q hq
  · exact Guard20.result q hq
  · exact Guard21.result q hq
  · exact Guard30.result q hq
  · exact Guard31.result q hq
  · exact Guard40.result q hq
  · exact Guard41.result q hq
  · exact Guard50.result q hq
  · exact Guard51.result q hq
  · exact Guard60.result q hq
  · exact Guard61.result q hq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
end
