module

public import ConductorDescent.Interval.DigitsDouble
public import ConductorDescent.Interval.DigitsOpposite

/-!
# Excluding the two isolated selections
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49}
  {m r : Fin 7 → ℕ} {e : Fin 7 → Bool} {d : Fin 7}

theorem Admissible.swap (h : Admissible a b) : Admissible b a := by
  refine ⟨h.2.1, h.1, fun t ne => ?_⟩
  obtain ⟨f, hf⟩ := h.2.2 t ne
  refine ⟨f, fun j => ?_⟩
  rw [← hf j, count, count, Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
  rfl

/-- Either one double slot or two opposite single slots carry the selection. -/
@[expose]
def Isolated (m r : Fin 7 → ℕ) (e : Fin 7 → Bool) (d : Fin 7) : Prop :=
  d ≠ 0 ∧
    ((m d = 2 ∧ m (-d) = 0 ∧ r d + r (-d) = 0 ∧
      ∀ i, 0 < m i → (e i = true ↔ i = d)) ∨
    (m d = 1 ∧ m (-d) = 1 ∧ Only d m ∧ Gap d r ∧
      ∀ i, 0 < m i → (e i = true ↔ i = d ∨ i = -d)))

theorem Admissible.no_isolated (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r)
    (zero : e 0 = false) (x : Accepts m e) (y : Accepts r e)
    (size : part r e = 0) (iso : Isolated m r e d) : False := by
  have dv (t) : 7 ∣ cross (selected a e) t := by
    have empty := right.selected_card zero
    rw [size, zero_mul] at empty
    have eq : cross (selected b e) t = 0 := by have := cross_bound (selected b e) t; omega
    simpa only [eq, add_zero] using h.crossings left right zero x y t
  obtain ⟨ne, split⟩ := iso
  rcases split with ⟨two, no, gap, all⟩ | ⟨one, neg, only, gap, all⟩
  · have eq : selected a e = sites (grade ∘ a) d := by
      ext u
      simp only [selected, sites, mem_filter, mem_univ, true_and]
      exact all _ (left.used u)
    rw [eq] at dv
    exact h.no_double n left right ne two no gap dv
  have eq : selected a e = sites (grade ∘ a) d ∪ sites (grade ∘ a) (-d) := by
    ext u
    simp only [selected, sites, mem_union, mem_filter, mem_univ, true_and]
    exact all _ (left.used u)
  rw [eq] at dv
  exact h.no_opposite n left right ne one neg only gap dv

end ConductorDescent.Interval.Digits
