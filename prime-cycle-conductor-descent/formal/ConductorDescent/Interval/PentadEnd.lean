module

public import ConductorDescent.Interval.PentadTranslate

/-!
# Opposite agreement counts at eighteen

The fifth-label test gives nine lags without an agreement. In
the seventh labels those lags require at least 108 agreements,
but the two inventories supply only 84.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Finset Digits
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → Fin 5} {C D : G → Fin 7}

/-- The seventh populations of a negative row that lacks fifth label zero. -/
@[expose]
def Seventh (C : G → Fin 7) : Prop :=
  ∃ j, ∀ i, (sites C i).card = if i = j then 6 else 2

theorem Seventh.total (c : Seventh C) (n : Fintype.card G = 18) :
    (∑ t ∈ univ.erase (1 : G), column C t 0) = 42 := by
  obtain ⟨j,h⟩ := c
  have sum : (∑ t, column C t 0) = 60 := by
    simp only [column_cuts,sub_zero]
    rw [sum_comm]
    simp only [cuts_sum,h]
    have value (i : Fin 7) :
        (if i = j then 6 else 2) * (if i = j then 6 else 2) =
        (if i = j then 32 else 0) + 4 := by split <;> decide
    simp [value,sum_add_distrib]
  have one : column C 1 0 = 18 := by simp [column,n]
  rw [← add_sum_erase univ _ (mem_univ (1 : G)),one] at sum
  omega

theorem mismatch (n : Fintype.card G = 18) {π : G →* Two}
    (h : Halves π) (c : Seventh C) (d : Seventh D)
    (need : ∀ t ∈ Even.lifts π other, 12 ≤ column C t 0 + column D t 0) : False := by
  have sub : Even.lifts π other ⊆ univ.erase (1 : G) := by
    intro t ht
    exact mem_erase.mpr ⟨(Even.mem_lifts.mp ht).1,mem_univ _⟩
  have le := (sum_le_sum need).trans (sum_le_sum_of_subset sub)
  have card : (Even.lifts π other).card = 9 := h.count true
  rw [sum_const,card,smul_eq_mul,sum_add_distrib,c.total n,d.total n] at le
  omega

/-- The two-coordinate obstruction for any group of order eighteen. -/
theorem exclude (n : Fintype.card G = 18)
    (a : Inventory A) (b : Inventory B) (rule : Rule A B)
    (c : (inventory A).get 0 = 0 → Seventh C) (d : (inventory B).get 0 = 0 → Seventh D)
    (need : ∀ t, t ≠ 1 → (columnRow A B t).get 0 = 0 →
      12 ≤ column C t 0 + column D t 0) : False := by
  obtain ⟨π,h⟩ := quotient n
  obtain ⟨u,v,w⟩ := forced h n a b rule
  exact mismatch n h (c u) (d v) fun t ht => need t (Even.mem_lifts.mp ht).1 (w t ht)

end ConductorDescent.Interval.Pentad
