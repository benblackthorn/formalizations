module

public import ConductorDescent.Interval.LabelsMarked

/-!
# Directed comparisons in the two rows

Use one coordinate for each of the six unmarked slots. The coordinates
may be in the label group or in the integers. A new assignment respects
the old one when equal directed differences stay equal.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

/-- One coordinate for each unmarked slot. -/
abbrev Place := Fin 3 ⊕ Fin 3

/-- The two ordered endpoints of one comparison. -/
abbrev Ends := Option (Fin 3) × Option (Fin 3)

/-- The row containing the edge is part of its index. -/
abbrev Edge := Ends ⊕ Ends

variable {E F : Type} [AddCommGroup E] [AddCommGroup F]

/-- Read both triples in one vector. -/
abbrev pair {T : Type} (a b : Fin 3 → T) := Sum.elim a b

/-- Directed difference of the two slot coordinates in the indicated row. -/
@[expose]
def edge (x : Place → E) : Edge → E :=
  Sum.elim (fun e => gap (x ∘ Sum.inl) e.1 e.2) (fun e => gap (x ∘ Sum.inr) e.1 e.2)

/-- Every equality of directed differences for x is preserved by y. -/
@[expose]
def Fits (x : Place → E) (y : Place → F) : Prop :=
  ∀ s t, edge x s = edge x t → edge y s = edge y t

theorem edge_add (x y : Place → E) (e : Edge) :
    edge (x + y) e = edge x e + edge y e := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> cases i <;> cases j <;>
    simp [edge, gap] <;> abel

theorem edge_smul (a : ℤ) (x : Place → E) (e : Edge) :
    edge (a • x) e = a • edge x e := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> cases i <;> cases j <;> simp [edge, gap, smul_sub]

variable {x : Place → E} {y z : Place → F}

theorem Fits.add (u : Fits x y) (v : Fits x z) : Fits x (y + z) := by
  intro i j h
  rw [edge_add, edge_add, u i j h, v i j h]

theorem Fits.scale (u : Fits x y) (a : ℤ) : Fits x (a • y) := by
  intro i j h
  rw [edge_smul, edge_smul, u i j h]

theorem Fits.divide {y : Place → ℤ} {a : ℤ} (u : Fits x (a • y)) (nz : a ≠ 0) :
    Fits x y := by
  intro i j h
  have e := u i j h
  rw [edge_smul, edge_smul, smul_eq_mul, smul_eq_mul] at e
  exact mul_left_cancel₀ nz e

/-- A representation of the labels by integral comparison vectors.
The coefficients before taking pth powers will give the rotations to
undo, with no cyclic generator fixed in advance. -/
@[expose]
def Spanned {k : ℕ} (p : ℕ) (x : Place → Label k) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → Place → ℤ) (c : I → Label k),
    (∀ i, Fits x (v i)) ∧ ∀ j, p • (∑ i, v i j • c i) = x j

end ConductorDescent.Interval.Motion
