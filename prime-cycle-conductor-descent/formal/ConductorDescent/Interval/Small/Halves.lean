module

import ConductorDescent.SmallNorm.HalfTest
public import ConductorDescent.Interval.LabelsBin
import Mathlib.GroupTheory.Sylow

/-!
# A balanced character with values in the two signs
-/

public section

namespace ConductorDescent.Interval.Small.Signs

open Boundary Finset Labels
open scoped Classical

universe u

variable {k j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {χ : G → ℤ} {z w : ℂ}

/-- The character of the quotient by an index-two subgroup. -/
structure Balanced [Group G] (χ : G → ℤ) : Prop where
  one : χ 1 = 1
  sign : ∀ x, χ x = 1 ∨ χ x = -1
  mul : ∀ x t, χ x * χ (x * t) = χ t
  total : ∑ x, χ x = 0

variable [Group G]

theorem split (n : Fintype.card G = 14) : ∃ χ : G → ℤ, Balanced χ := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨H, h⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 7 (n := 1)
    (by rw [Nat.card_eq_fintype_card, n]; decide)
  obtain ⟨s, half, one, shift⟩ := SmallNorm.halves_of_index_two H h (by simpa using n)
  let χ := fun x => if s x then (-1 : ℤ) else 1
  refine ⟨χ, by simp [χ, one], fun x => ?_, fun x t => ?_, ?_⟩
  · unfold χ; split <;> simp
  · have e := shift x t
    unfold χ
    cases sx : s x <;> cases sy : s (x * t) <;> cases st : s t <;>
      simp [sx, sy, st] at e ⊢
  have diff (x) : χ x = ((if s x then 0 else 1 : ℕ) : ℤ) -
      ((if s x then 1 else 0 : ℕ) : ℤ) := by
    unfold χ; cases s x <;> simp
  simp only [diff, sum_sub_distrib, ← Nat.cast_sum, half.1, half.2, sub_self]

end ConductorDescent.Interval.Small.Signs
