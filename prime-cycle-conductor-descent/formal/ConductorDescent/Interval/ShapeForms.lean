module

public import ConductorDescent.Interval.ShapePartner

/-!
# The five arrangements of three paired magnitudes

After permuting the slots and choosing a sign for each row, three
distinct magnitudes in the first row give two rows differing at most
in the sign of the last entry. Otherwise each row has a repeated
magnitude and the rows share their third entry.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

/-- The two alignments of three distinct magnitudes or one of
the three arrangements with a repeated magnitude. -/
abbrev Layout := Bool ⊕ Option Bool

/-- Flip the third entry in the second row if requested. -/
abbrev Layout.aligned (flip : Bool) : Layout := .inl flip

/-- Each row repeats a label. -/
abbrev Layout.repeated : Layout := .inr (some false)

/-- Each row contains two opposite labels. -/
abbrev Layout.opposite : Layout := .inr (some true)

/-- Only the second row has opposite labels. -/
abbrev Layout.mixed : Layout := .inr none

variable {E : Type} [Neg E] {k p q : ℕ} {a b : Fin 3 → Label k}

/-- First row of a paired arrangement. -/
@[expose]
def Layout.first (w : Layout) (x y z : E) : Fin 3 → E :=
  match w with
  | .inl _ => ![x, y, z]
  | .inr (some false) | .inr none => ![x, x, y]
  | .inr (some true) => ![x, -x, y]

/-- Second row of a paired arrangement. -/
@[expose]
def Layout.second (w : Layout) (x y z : E) : Fin 3 → E :=
  match w with
  | .inl false => ![x, y, z]
  | .inl true => ![x, y, -z]
  | .inr (some false) => ![z, z, y]
  | .inr (some true) | .inr none => ![z, -z, y]

/-- Three different nonzero magnitudes. -/
structure Three (x y z : Label k) : Prop where
  first : x ≠ 0
  second : y ≠ 0
  third : z ≠ 0
  xy : ¬ Same x y
  xz : ¬ Same x z
  yz : ¬ Same y z

theorem Three.exchange {x y z : Label k} (h : Three x y z) : Three z y x :=
  ⟨h.third, h.second, h.first, fun e => h.yz e.symm, fun e => h.xz e.symm, fun e => h.xy e.symm⟩

/-- A normalized choice of the three representatives. -/
@[expose]
def Arranged (k p q : ℕ) : Prop :=
  ∃ (w : Layout) (x y z : Label k), Three x y z ∧
    Failure p q (w.first x y z) (w.second x y z)

theorem row_eq {E : Type} (x : Fin 3 → E) : x = ![x 0, x 1, x 2] := by
  ext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> rfl

end ConductorDescent.Interval.Shape
