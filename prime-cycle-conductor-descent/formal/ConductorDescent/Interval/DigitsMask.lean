module

public import ConductorDescent.Interval.DigitsTests
import ConductorDescent.Interval.ParityCuts

/-!
# Binary tests on the seven grades

Select the same grades in both rows. If membership changes
exactly at the selected differences then the pooled crossing
count is divisible by seven at every lag.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {a b : G → Fin 49} {m r : Fin 7 → ℕ}
    {e : Fin 7 → Bool}

/-- On occupied pairs the binary difference agrees with grade subtraction. -/
@[expose]
def Accepts (m : Fin 7 → ℕ) (e : Fin 7 → Bool) : Prop :=
  ∀ i j, 0 < m i → 0 < m j → e (i - j) = (e i != e j)

/-- Number of selected slots. -/
@[expose]
def part (m : Fin 7 → ℕ) (e : Fin 7 → Bool) : ℕ := ∑ i, if e i then m i else 0

/-- All selected sites. -/
@[expose]
def selected (a : G → Fin 49) (e : Fin 7 → Bool) : Finset G :=
  univ.filter fun x => e (grade (a x))

theorem Uniform.used (h : Uniform (adjoin a) m) (x : G) : 0 < m (grade (a x)) := by
  rw [← h.row]
  refine lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem Uniform.selected_card (h : Uniform (adjoin a) m) (zero : e 0 = false) :
    (selected a e).card = part m e * 7 := by
  rw [selected, card_filter, ← sum_fiberwise univ (grade ∘ a), part, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have eq (x : G) (hx : x ∈ univ.filter (fun y => (grade ∘ a) y = i)) : grade (a x) = i :=
    (mem_filter.mp hx).2
  rw [sum_congr rfl (fun x hx => congrArg (fun j => if e j then 1 else 0 : Fin 7 → ℕ)
    (eq x hx)), sum_const, smul_eq_mul]
  change (sites (grade ∘ a) i).card * _ = _
  by_cases hi : i = 0
  · simp [hi, zero]
  have count := h.grades i
  rw [ite_eq_right hi, add_zero] at count
  simp [count]

variable [Group G]

theorem Uniform.selected_cross (h : Uniform (adjoin a) m) (ok : Accepts m e)
    (t : G) :
    (∑ d, if e d then column (grade ∘ a) t d else 0) = 2 * cross (selected a e) t := by
  rw [two_mul]
  conv_rhs => lhs; rw [← cross_compl]
  rw [cross_indicator, cross_indicator, ← sum_add_distrib]
  rw [← sum_filter]
  simp only [column]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have change := ok _ _ (h.used x) (h.used (x * t))
  simp only [Function.comp_apply]
  cases ex : e (grade (a x)) <;> cases ey : e (grade (a (x * t))) <;>
    simp [selected, change, ex, ey]

end ConductorDescent.Interval.Digits
