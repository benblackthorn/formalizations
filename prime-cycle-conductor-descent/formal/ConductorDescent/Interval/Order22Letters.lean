module

public import ConductorDescent.Interval.Order22Edges

/-!
# The three ratios to a singleton

The edge budget rules out equal values at different indices.
Dividing by the singleton value gives three distinct nontrivial
letters in the original odd alphabet.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}

/-- The label of a block relative to the singleton. -/
@[expose]
noncomputable def relative (U : Table A) (i : Fin 4) := U.value i / U.value 0

/-- The three relative labels, as an unordered set. -/
@[expose]
noncomputable def letters (U : Table A) : Finset ℂ := full.image (relative U)

/-- A set of three nonidentity letters from the given alphabet. -/
structure Three (k : ℕ) (X : Finset ℂ) : Prop where
  size : X.card = 3
  member : ∀ z ∈ X, IsLetter k z
  away : (1 : ℂ) ∉ X

/-- The directed ratios of one row all avoid one. -/
@[expose]
def Apart (U : Table A) : Prop := ∀ i j, i ≠ j → U.value i / U.value j ≠ 1

theorem relative_ratio (hk : k ≠ 0) (h : IsRow k A) (U : Table A) (i j : Fin 4) :
    relative U i / relative U j = U.value i / U.value j :=
  div_div_div_cancel_right₀ (nz hk h U 0) _ _

theorem injective (hk : k ≠ 0) (h : IsRow k A) {U : Table A} (apart : Apart U) :
    Function.Injective (relative U) := by
  intro i j eq
  by_contra ne
  apply apart i j ne
  rw [← relative_ratio hk h U, eq]
  exact div_self (div_ne_zero (nz hk h U _) (nz hk h U _))

theorem three (hk : k ≠ 0) (h : IsRow k A) {U : Table A} (apart : Apart U) :
    Three k (letters U) := by
  have valid (i : Fin 4) : IsLetter k (U.value i) := by
    have pos : ∀ j, 0 < widths j := by decide
    obtain ⟨x, hx⟩ := card_pos.mp ((pos i).trans_eq (U.width i).symm)
    rw [← (mem_filter.mp hx).2, ← U.powered]
    exact letter_pow (h x)
  constructor
  · rw [letters, card_image_of_injective _ (injective hk h apart)]
    decide
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    rw [relative, div_eq_mul_inv, ← star_eq_inv hk (valid 0)]
    exact letter_product_star (valid _) (valid _)
  intro inside
  obtain ⟨i, hi, hit⟩ := mem_image.mp inside
  have : ∀ j ∈ full, j ≠ 0 := by decide
  exact apart _ _ (this i hi) hit

end ConductorDescent.Interval.Order22
