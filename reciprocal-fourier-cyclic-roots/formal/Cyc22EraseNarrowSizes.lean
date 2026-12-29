module

public import Cyc22EraseNarrowMasks

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical

/-- Position eleven steps from the given grid index. -/
@[expose] def buddy (k : G) : G := k + 11

/-- Even lift of the first narrow hole. -/
@[expose] def hole (i : Index) : G := 12 * ((holes i).1.val : G)

theorem sizes : ∀ i : Index, (A i).card = 11 ∧ (V i).card = 11 := by decide

theorem anchors : ∀ i : Index,
    (0 : G) ∈ A i ∧ (11 : G) ∈ A i ∧ (1 : G) ∈ V i ∧ (11 : G) ∈ V i ∧
    hole i ∉ V i ∧ (hole i).val % 2 = 0 := by decide

theorem missing : ∀ (i : Index) (k : G),
    k ≠ 1 → k ≠ 12 → k ∉ A i → buddy k ∈ A i := by decide

theorem odd_columns : ∀ (i : Index) (k : G),
    k.val % 2 = 1 → k ∈ V i → k = 1 ∨ k = 11 := by decide

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
