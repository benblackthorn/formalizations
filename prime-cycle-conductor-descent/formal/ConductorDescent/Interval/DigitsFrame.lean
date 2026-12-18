module

public import ConductorDescent.Interval.DigitsQuotient

/-!
# Population tables forced on every quotient

Record the multiplicity and capacity conditions together with
the two projected tests. The full table counts exponents, while
the reduced table counts seventh powers.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {H : Type v} [Fintype H]

/-- One quotient row with all its labels and colours. -/
structure Frame (F : ℕ) (m : Fin 7 → ℕ) (A : H → Fin 49 → ℕ)
    (D : H → Fin 7 → ℕ) : Prop where
  slots : Four m
  full : ∀ j, (∑ y, A y j) + (if j = 0 then 1 else 0) = m (grade j)
  size : ∀ y, (∑ j, D y j) = F
  totals : ∀ d, (∑ y, D y d) + (if d = 0 then 1 else 0) = m d * 7
  fold : ∀ y d, D y d = ∑ c, A y (join d c)

variable [Group H] {G : Type u} [Fintype G] [Group G] {π : G →* H}
  {a b : G → Fin 49} {m : Fin 7 → ℕ}

omit [Fintype H] in
private theorem fold (π : G →* H) (a : G → Fin 49) (y : H) (d : Fin 7) :
    table π (grade ∘ a) y d = ∑ c, table π a y (join d c) := by
  have eq (j : Fin 49) : table π a y j =
      ((univ.filter fun x => π x = y).filter fun x => a x = j).card :=
    congrArg card (by ext; simp [sites, and_comm])
  simp only [eq, card_filter]
  rw [sum_comm]
  have left : table π (grade ∘ a) y d =
      ((univ.filter fun x => π x = y).filter fun x => grade (a x) = d).card :=
    congrArg card (by ext; simp [sites, and_comm])
  rw [left, card_filter]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨⟨i, j⟩, hx⟩ := digits.surjective (a x)
  change join i j = a x at hx
  have sep (c : Fin 7) : join i j = join d c ↔ i = d ∧ j = c := by
    change digits (i, j) = digits (d, c) ↔ _
    rw [digits.injective.eq_iff, Prod.mk.injEq]
  simp [← hx, grade_join, sep, ite_and]

theorem Uniform.frame (h : Uniform (adjoin a) m) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) :
    Frame (population π univ 1) m (table π a) (table π (grade ∘ a)) := by
  refine ⟨h.four n, fun j => ?_, fun y => ?_, fun d => ?_, fold π a⟩
  · rw [table_total, h.row]
  · rw [table_size, population_equal onto]
  rw [table_total, h.grades]

end ConductorDescent.Interval.Digits
