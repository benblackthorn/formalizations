module

public import Order25FifthCensusStatement

/-! Identify the catalogue of distinct cells with the label set of a surjection having the same
fibres. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Solution

open scoped Classical

/-- Assign the represented matrix its cell in the catalogue for the specified predicate. -/
def printed {X : Type} (P : Square → Prop) (cell : Square → Square → Prop)
    (read : X → Square) (inside : ∀ x, P (read x)) (x : X) : Catalogue P cell :=
  ⟨cell (read x),read x,inside x,rfl⟩

/-- Pointwise readback, even if the same labelled square is supplied
    through several witnesses. No injectivity of read is required. -/
theorem compare_images {X C : Type} (P : Square → Prop) (cell : Square → Square → Prop)
    (read : X → Square) (inside : ∀ x, P (read x))
    (cover : ∀ H, P H → ∃ x, read x=H)
    (f : X → C) (onto : Function.Surjective f)
    (same : ∀ x y, cell (read x) = cell (read y) ↔ f x = f y) :
    ∃ e : Catalogue P cell ≃ C, ∀ x, e (printed P cell read inside x) = f x := by
  let g := printed P cell read inside
  have every : Function.Surjective g := by
    rintro ⟨s,H,h,hs⟩
    obtain ⟨x,hx⟩ := cover H h
    exact ⟨x,Subtype.ext ((congrArg cell hx).trans hs)⟩
  let t : Catalogue P cell → C := fun z => f (Classical.choose (every z))
  have at_x (x : X) : t (g x) = f x := by
    exact (same (Classical.choose (every (g x))) x).mp
      (congrArg Subtype.val (Classical.choose_spec (every (g x))))
  have ht : Function.Bijective t := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := every a
      obtain ⟨y,rfl⟩ := every b
      rw [at_x,at_x] at hab
      exact Subtype.ext ((same x y).mpr hab)
    · intro z
      obtain ⟨x,rfl⟩ := onto z
      exact ⟨g x,at_x x⟩
  exact ⟨Equiv.ofBijective t ht,at_x⟩

end LegendrePairs.Order25.FifthCensus.Solution
