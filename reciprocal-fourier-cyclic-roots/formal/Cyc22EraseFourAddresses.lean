module

public import Cyc22EraseFourTemplates

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame

/-- First bit: narrower shore first. Next two bits: long layers on the wider,
then narrower shore. Last bit: M₊ instead of M₋. Both affine frames are free. -/
abbrev Code := Bool × Bool × Bool × Bool × MapKey × MapKey × Fin 14

/-- Wider support obtained by placing the transformed row layers. -/
@[expose] def wider (r s : Bool) (w : MapKey) := put r (move w (row s))
/-- Narrower support obtained by placing the transformed column layers. -/
@[expose] def narrower (k s : Bool) (g : MapKey) (j : Fin 14) :=
  put k (move g (column s j))

/-- Ordering of the supports selected by an orientation bit. -/
@[expose] def orient (o : Bool) (A V : Finset G) : Point :=
  if o then (V, A) else (A, V)

/-- Support pair decoded from orientation, layer choices, maps and template. -/
@[expose] def emit : Code → Point
  | (o, r, k, s, w, g, j) => orient o (wider r s w) (narrower k s g j)

theorem row_cards (s : Bool) (w : MapKey) :
    (move w (row s)).1.card = 5 ∧ (move w (row s)).2.card = 5 ∧
    ((move w (row s)).2 \ (move w (row s)).1).card = 1 := by
  obtain ⟨x, y, z⟩ := move_cards w (row s)
  rw [(row_data s).2.2.1, Finset.card_singleton] at z
  exact ⟨x.trans (row_data s).1, y.trans (row_data s).2.1, z⟩

theorem column_cards (s : Bool) (g : MapKey) (j : Fin 14) :
    (move g (column s j)).1.card = 4 ∧ (move g (column s j)).2.card = 4 ∧
    ((move g (column s j)).2 \ (move g (column s j)).1).card = 3 := by
  obtain ⟨x, y, z⟩ := move_cards g (column s j)
  obtain ⟨a, b, d⟩ := column_data s j
  exact ⟨x.trans a, y.trans b, z.trans d⟩

theorem wide_sizes (r s : Bool) (w : MapKey) :
    (wider r s w).card = 11 ∧ minoritySize (wider r s w) = 5 ∧
    doubled (wider r s w) = 1 := by
  have h := put_sizes r (move w (row s))
  obtain ⟨x, y, z⟩ := row_cards s w
  rw [x, y, z] at h
  exact h

theorem narrow_sizes (k s : Bool) (g : MapKey) (j : Fin 14) :
    (narrower k s g j).card = 11 ∧ minoritySize (narrower k s g j) = 4 ∧
    doubled (narrower k s g j) = 3 := by
  have h := put_sizes k (move g (column s j))
  obtain ⟨x, y, z⟩ := column_cards s g j
  rw [x, y, z] at h
  exact h

theorem emit_data (a : Code) :
    (emit a).1.card = 11 ∧ (emit a).2.card = 11 ∧ wallIndex (emit a) = 4 ∧
    assignment (emit a) = (3, 1) := by
  rcases a with ⟨o, r, k, s, w, g, j⟩
  obtain ⟨cw, aw, bw⟩ := wide_sizes r s w
  obtain ⟨cn, an, bn⟩ := narrow_sizes k s g j
  cases o <;> simp [emit, orient, wallIndex, assignment, cw, aw, bw, cn, an, bn]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
end
