module

public import ConductorDescent.Interval.DigitsInputs
public import ConductorDescent.Interval.DigitsColumns
public import ConductorDescent.Interval.DigitsWeight

/-!
# The row populations and the eight cycles of a lag

The identity lag has a separate peak. With that contribution
recorded explicitly the same identities can be summed over
any fibre of the time group.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {a b : G → Fin 49} {m : Fin 7 → ℕ}

/-- The grade multiplicities of a completed row. -/
@[expose]
def Four (m : Fin 7 → ℕ) : Prop := (∑ d, m d) = 4 ∧ 0 < m 0

theorem Uniform.row (h : Uniform (adjoin a) m) (j : Fin 49) :
    (sites a j).card + (if j = 0 then 1 else 0) = m (grade j) := by
  have eq := h j
  rw [count, Fintype.sum_option] at eq
  simpa only [adjoin, Option.elim_none, Option.elim_some, sites, card_filter,
    eq_comm (a := (0 : Fin 49)), add_comm] using! eq

theorem Uniform.grades (h : Uniform (adjoin a) m) (d : Fin 7) :
    (sites (grade ∘ a) d).card + (if d = 0 then 1 else 0) = m d * 7 := by
  have eq := h.labels d
  rw [Fintype.sum_option] at eq
  simpa only [adjoin, Option.elim_none, Option.elim_some, sites, card_filter,
    show grade 0 = 0 from rfl, eq_comm (a := (0 : Fin 7)), add_comm, Function.comp_apply]
    using! eq

theorem Uniform.four (h : Uniform (adjoin a) m) (n : Fintype.card G = 27) : Four m := by
  have mass := h.mass
  rw [Fintype.card_option, n] at mass
  refine ⟨by omega, ?_⟩
  rw [← show grade 0 = 0 from rfl, ← h.row 0]
  simp

variable [Group G] {t : G}

theorem Uniform.lag (h : Uniform (pooled a b t) m) (j : Fin 49) :
    column a t j + column b t j + (if j = 0 then 2 else 0) = m (grade j) := by
  have eq := h j
  rw [count, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at eq
  simp only [pooled, adjoin, diff, Option.elim_none, Option.elim_some, Sum.elim_inl,
    Sum.elim_inr, eq_comm (a := (0 : Fin 49))] at eq
  unfold column
  rw [← eq, add_add_add_comm]
  by_cases ht : j = 0
  · rw [ite_eq_left ht, ite_eq_left ht, add_comm]
    rfl
  rw [ite_eq_right ht, ite_eq_right ht, add_comm]
  rfl

theorem Uniform.difference (h : Uniform (pooled a b t) m) (d : Fin 7) :
    column (grade ∘ a) t d + column (grade ∘ b) t d + (if d = 0 then 2 else 0) = m d * 7 := by
  have eq := h.labels d
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at eq
  simp only [pooled, adjoin, diff, Option.elim_none, Option.elim_some, Sum.elim_inl,
    Sum.elim_inr, show grade 0 = 0 from rfl, grade_sub, eq_comm (a := (0 : Fin 7))] at eq
  simp only [column, Function.comp_apply]
  split <;> rename_i ht <;> simp only [ht, ↓reduceIte] at eq ⊢ <;> omega

theorem Uniform.eight (h : Uniform (pooled a b t) m) (n : Fintype.card G = 27) :
    (∑ d, m d) = 8 := by
  have eq := h.mass
  rw [Fintype.card_sum, Fintype.card_option, n] at eq
  omega

end ConductorDescent.Interval.Digits
