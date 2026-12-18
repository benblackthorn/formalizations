module

public import ConductorDescent.Applications.PentagonFrames

/-!
# Refining one time column

Each residue class at resolution m is the disjoint union of
the two corresponding classes at resolution twice m. Only the
first three binary refinements are needed.
-/

public section

namespace ConductorDescent.Pentagon

variable {q m : ℕ}

/-- The parent of a finer array of columns. -/
@[expose]
def parent (F : Frame q (2*m)) : Frame q m :=
  fun j d => F j.val d + F (j.val + m) d

/-- Representation of the parent cell by the two lifted time residues. -/
private def SameCell (m : ℕ) : Prop :=
  ∀ t : ZMod 24, ∀ j : ZMod m,
    ((t.val : ZMod m) = j ↔
      (t.val : ZMod (2*m)) = j.val ∨ (t.val : ZMod (2*m)) = j.val + m) ∧
      (j.val : ZMod (2*m)) ≠ j.val + m

private theorem cells (hm : m = 1 ∨ m = 2 ∨ m = 4) : SameCell m := by
  rcases hm with rfl | rfl | rfl <;> unfold SameCell <;> decide +kernel

theorem parent_columns (hm : m = 1 ∨ m = 2 ∨ m = 4) (u : Word q) :
    parent (columns (2*m) u) = columns m u := by
  funext j d
  rw [parent, columns, columns, columns, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨he, hn⟩ := cells hm i j
  by_cases h : (i.val : ZMod (2*m)) = j.val
  · have hx := he.mpr (Or.inl h)
    simp only [ite_eq_left hx, ite_eq_left h, ite_eq_right (h ▸ hn :
      (i.val : ZMod (2*m)) ≠ j.val + m), add_zero]
  simp only [ite_false, zero_add, he, h, false_or]

end ConductorDescent.Pentagon
