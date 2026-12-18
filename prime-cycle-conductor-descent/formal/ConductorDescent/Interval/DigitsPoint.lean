module

public import ConductorDescent.Interval.DigitsFirst

/-!
# Singletons in a nonzero grade

At a grade with one slot the time moment at each colour is
the position of its unique occurrence in the quotient.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {Q : Type v} [AddCommGroup Q]
  {a : G → Fin 49} {m : Fin 7 → ℕ} {j : Fin 49} {d : Fin 7}

theorem grade_neg (j : Fin 49) : grade (-j) = -grade j := by
  exact (by decide : ∀ x, grade (-x) = -grade x) j

theorem Uniform.none (h : Uniform (adjoin a) m) (p : G → Q)
    (empty : m (grade j) = 0) : moment a p j = 0 := by
  have count := h.row j
  rw [empty] at count
  have eq : sites a j = ∅ := card_eq_zero.mp (by omega)
  rw [moment, ← sum_filter]
  change ∑ x ∈ sites a j, p x = 0
  rw [eq, sum_empty]

theorem Uniform.single (h : Uniform (adjoin a) m) (p : G → Q)
    (small : m (grade j) = 1) (ne : grade j ≠ 0) :
    ∃ x : G, a x = j ∧ moment a p j = p x := by
  have no : j ≠ 0 := fun e => ne (e ▸ rfl)
  have count := h.row j
  rw [small, ite_eq_right no, add_zero] at count
  obtain ⟨x, eq⟩ := card_eq_one.mp count
  have mem : x ∈ sites a j := by rw [eq]; simp
  refine ⟨x, (mem_filter.mp mem).2, ?_⟩
  rw [moment, ← sum_filter]
  change ∑ y ∈ sites a j, p y = p x
  rw [eq, sum_singleton]

theorem Uniform.position (h : Uniform (adjoin a) m) (p : G → Q)
    (small : m d = 1) (ne : d ≠ 0) {x : G} (hx : grade (a x) = d) :
    moment a p (a x) = p x := by
  obtain ⟨y, eq, same⟩ := h.single p (hx ▸ small : m (grade (a x)) = 1) (hx ▸ ne)
  have count := h.row (a x)
  have ax : a x ≠ 0 := fun e => ne (hx.symm.trans (e ▸ rfl))
  rw [hx, small, ite_eq_right ax, add_zero] at count
  have mem (z : G) (hz : a z = a x) : z ∈ sites a (a x) := mem_filter.mpr ⟨mem_univ _, hz⟩
  have yx : y = x := card_le_one.mp count.le _ (mem _ eq) _ (mem _ rfl)
  rwa [yx] at same

end ConductorDescent.Interval.Digits
