module

public import ConductorDescent.Interval.DigitsParity
import ConductorDescent.Interval.OppositeCuts

/-!
# Opposite single slots cannot be an isolated binary mask

A directed difference counts one exit and one entrance
with specified labels. The antisymmetry argument applies
before any quotient is taken.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49}
  {m r : Fin 7 → ℕ} {d : Fin 7}

/-- Grade support in a specified three-term progression. -/
@[expose]
def Only (d : Fin 7) (m : Fin 7 → ℕ) : Prop :=
  ∀ i, 0 < m i → i = 0 ∨ i = d ∨ i = -d

/-- No directed difference of the specified grade occurs. -/
@[expose]
def Gap (d : Fin 7) (m : Fin 7 → ℕ) : Prop :=
  ∀ i j, 0 < m i → 0 < m j → i - j ≠ d

private theorem indicator :
    ∀ d i j : Fin 7, d ≠ 0 → (i = 0 ∨ i = d ∨ i = -d) → (j = 0 ∨ j = d ∨ j = -d) →
    (if i - j = d then 1 else 0 : ℕ) =
      (if i = d then (if ¬ (j = d ∨ j = -d) then 1 else 0) else 0) +
      (if ¬ (i = d ∨ i = -d) then (if j = -d then 1 else 0) else 0) := by decide +kernel

private theorem expand (S T : Finset G) (t : G) :
    cuts S T t = ∑ x, if x ∈ S then (if x * t ∈ T then 1 else 0) else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, cuts_from]

theorem Admissible.no_opposite (h : Admissible a b) (n : Fintype.card G = 27)
    (left : Uniform (adjoin a) m) (right : Uniform (adjoin b) r)
    (ne : d ≠ 0) (one : m d = 1) (neg : m (-d) = 1) (only : Only d m) (gap : Gap d r)
    (dv : ∀ t, 7 ∣ cross (sites (grade ∘ a) d ∪ sites (grade ∘ a) (-d)) t) : False := by
  have pos := left.grades d
  have min := left.grades (-d)
  rw [ite_eq_right ne, add_zero, one, one_mul] at pos
  rw [ite_eq_right (neg_ne_zero.mpr ne), add_zero, neg, one_mul] at min
  have dis : Disjoint (sites (grade ∘ a) d) (sites (grade ∘ a) (-d)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (by decide : ∀ k : Fin 7, k ≠ 0 → k ≠ -k) d ne
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  apply opposite_cuts (by decide) (by decide) n pos min dis rfl dv
  intro t
  have zero : column (grade ∘ b) t d = 0 := sum_eq_zero fun x _ =>
    ite_eq_right (gap _ _ (right.used x) (right.used (x * t)))
  have eq := h.divides ne t
  rw [zero, add_zero] at eq
  convert eq using 1
  rw [expand, expand, ← sum_add_distrib, column]
  refine sum_congr rfl fun x _ => ?_
  simp only [sites, mem_filter, mem_univ, true_and, mem_compl, mem_union]
  exact (indicator d _ _ ne (only _ (left.used x)) (only _ (left.used (x * t)))).symm

end ConductorDescent.Interval.Digits
