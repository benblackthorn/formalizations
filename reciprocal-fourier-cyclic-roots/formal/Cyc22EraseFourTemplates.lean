module

public import Cyc22EraseFourFrames

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame

/-- (hole ∪ minority-only, double ∪ minority-only) before the row affine map. -/
@[expose] def row (plus : Bool) : LayerPair :=
  if plus then ({1, 3, 4, 5, 9}, {0, 3, 4, 5, 9})
  else ({1, 3, 7, 8, 9}, {0, 3, 7, 8, 9})

/-- (H,I), with the common column at zero and the sum of H equal to one. -/
@[expose] def template (j : Fin 14) : LayerPair :=
  match j.val with
  | 0 => ({0, 6, 7, 10}, {0, 1, 5, 2})
  | 1 => ({0, 6, 7, 10}, {0, 1, 5, 3})
  | 2 => ({0, 6, 7, 10}, {0, 1, 5, 4})
  | 3 => ({0, 6, 7, 10}, {0, 1, 5, 8})
  | 4 => ({0, 6, 7, 10}, {0, 1, 5, 9})
  | 5 => ({0, 6, 8, 9}, {0, 7, 10, 1})
  | 6 => ({0, 6, 8, 9}, {0, 7, 10, 2})
  | 7 => ({0, 6, 8, 9}, {0, 7, 10, 3})
  | 8 => ({0, 6, 8, 9}, {0, 7, 10, 4})
  | 9 => ({0, 6, 8, 9}, {0, 7, 10, 5})
  | 10 => ({0, 2, 3, 7}, {0, 1, 5, 8})
  | 11 => ({0, 1, 5, 6}, {0, 3, 7, 8})
  | 12 => ({0, 5, 8, 10}, {0, 2, 6, 9})
  | _ => ({0, 1, 3, 8}, {0, 5, 9, 10})

theorem row_data : ∀ b : Bool,
    (row b).1.card = 5 ∧ (row b).2.card = 5 ∧
    (row b).2 \ (row b).1 = {0} ∧ (row b).1 \ (row b).2 = {1} ∧
    decide (4 ∈ (row b).2) = b := by decide

/-- Column template with the indicated layer order. -/
@[expose] def column (plus : Bool) (j : Fin 14) : LayerPair :=
  if plus then template j else (template j).swap

theorem column_data : ∀ (plus : Bool) (j : Fin 14),
    (column plus j).1.card = 4 ∧ (column plus j).2.card = 4 ∧
    ((column plus j).2 \ (column plus j).1).card = 3 := by decide

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
end
