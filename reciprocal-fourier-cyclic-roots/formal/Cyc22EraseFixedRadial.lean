module

public import Cyc22EraseNarrowRadial
public import Cyc22EraseTripleRadial
public import Cyc22EraseWideRadial
public import Cyc22EraseFiveRadial

public section

/- Direct fixed-address providers, always with wider rows and narrower columns.
   The input labels, not their cardinalities, select the required result. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Fixed
open scoped BigOperators Classical

/-- Disjoint union of the narrow, triple, wide and five-case indices. -/
abbrev Index := Narrow.Index ⊕ (Triple.Index ⊕ (Wide.Index ⊕ Five.Index))

/-- First support selected from the four indexed families. -/
@[expose] def A : Index → Finset G
  | .inl i => Narrow.A i
  | .inr (.inl i) => Triple.A i
  | .inr (.inr (.inl i)) => Wide.A i
  | .inr (.inr (.inr i)) => Five.V i

/-- Second support selected from the four indexed families. -/
@[expose] def V : Index → Finset G
  | .inl i => Narrow.V i
  | .inr (.inl i) => Triple.V i
  | .inr (.inr (.inl i)) => Wide.V i
  | .inr (.inr (.inr i)) => Five.A i

theorem radial (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22) :
    Radial q (A i) (V i) := by
  rcases i with i|i
  · exact Narrow.radial i q hq
  rcases i with i|i
  · exact Triple.radial i q hq
  rcases i with i|i
  · exact Wide.radial i q hq
  · exact Five.original i q hq

theorem at_labels {X Y : Finset G} (i : Index) (rows : X = A i) (cols : Y = V i)
    (q : ℂ) (hq : IsPrimitiveRoot q 22) : Radial q X Y := by
  rw [rows,cols]
  exact radial i q hq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Fixed
end
