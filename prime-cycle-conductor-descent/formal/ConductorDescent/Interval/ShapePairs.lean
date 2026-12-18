module

public import ConductorDescent.Interval.BasisPrime

/-!
# Equal magnitudes on the six slots

If there is no lone marked incidence, then every nonzero label has
another occurrence up to sign. Three different magnitudes must then
account for all six places.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p : ℕ} {x y z : Label k} {a b : Fin 3 → Label k} {f : Place → Label k}

/-- Equality up to reversal of an entire row. -/
@[expose]
def Same (x y : Label k) : Prop := x = y ∨ x = -y

theorem Same.refl (x : Label k) : Same x x := Or.inl rfl

theorem Same.symm (h : Same x y) : Same y x := by
  rcases h with rfl | rfl
  · exact Same.refl _
  exact Or.inr (neg_neg _).symm

theorem Same.trans (h : Same x y) (g : Same y z) : Same x z := by
  rcases h with rfl | rfl
  · exact g
  rcases g with rfl | rfl
  · exact Or.inr rfl
  exact Or.inl (neg_neg _)

theorem Same.nz (h : Same x y) (nx : x ≠ 0) : y ≠ 0 := by
  rintro rfl
  rcases h with eq | eq <;> simp [eq] at nx

theorem Same.neg (x : Label k) : Same (-x) x := Or.inr rfl

/-- Occurrences of a given magnitude. -/
@[expose]
noncomputable def places (f : Place → Label k) (x : Label k) :=
  univ.filter (fun i => Same (f i) x)

theorem mem_places {i : Place} : i ∈ places f x ↔ Same (f i) x := by
  simp [places]

theorem separate (ne : ¬ Same x y) (f : Place → Label k) :
    Disjoint (places f x) (places f y) :=
  disjoint_left.mpr fun _ l r => ne ((mem_places.mp l).symm.trans (mem_places.mp r))

theorem Same.places_eq (h : Same x y) (f : Place → Label k) :
    places f x = places f y := by
  ext
  simp only [mem_places]
  exact ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

/-- Every place has precisely one distinct partner, and no place is zero. -/
@[expose]
def Paired (f : Place → Label k) : Prop :=
  ∀ i, f i ≠ 0 ∧ (places f (f i)).card = 2

end ConductorDescent.Interval.Shape
