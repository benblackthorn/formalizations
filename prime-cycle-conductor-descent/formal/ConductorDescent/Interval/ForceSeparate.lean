module

public import ConductorDescent.Interval.ForceScores
public import ConductorDescent.Interval.ForceVectors

/-!
# Linear certificates of incompatibility

One linear form smaller on every possible lag than its
projected average suffices. The reverse strict inequality
gives the same contradiction.
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

/-- A prescribed test fails on one entire fibre. -/
@[expose]
def separated (p : Shape) (x y : Row) (upper : Bool) (k : Fin 7 → ℕ) : Bool :=
  let M := amount p x y k
  decide (k 0 = 0) && (vectors.all fun m => !accepted p x y m ||
    decide (if upper then 9 * (score k m * 7) < M else M < 9 * (score k m * 7)))

private theorem average {G : Type u} (S : Finset G) (size : S.card = 9)
    (f : G → ℕ) (upper : Bool)
    (h : ∀ t ∈ S, if upper then 9 * f t < ∑ u ∈ S, f u else ∑ u ∈ S, f u < 9 * f t) :
    False := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · have lt := sum_lt_sum_of_nonempty ne h
    rw [sum_const, smul_eq_mul, size, ← mul_sum] at lt
    exact lt_irrefl _ lt
  have lt := sum_lt_sum_of_nonempty ne h
  rw [sum_const, smul_eq_mul, size, ← mul_sum] at lt
  exact lt_irrefl _ lt

theorem consistent {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three} {p : Shape}
    {a b : G → Fin 49} {ε upper : Bool} {k : Fin 7 → ℕ}
    (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) (v : Valid p.1) (w : Valid p.2)
    (bad : separated p (read (table π (grade ∘ a)) p.1)
      (read (table (view π ε) (grade ∘ b)) p.2) upper k = true) : False := by
  simp only [separated, Bool.and_eq_true, decide_eq_true_eq] at bad
  refine average _ (Nine.size n onto (Multiplicative.ofAdd 1)) (value a (signed ε b) k)
    upper fun t ht => ?_
  have pos := (mem_filter.mp ht).2
  have ne : t ≠ 1 := by
    rintro rfl
    rw [map_one] at pos
    exact (by decide : (1 : Nine.Three) ≠ Multiplicative.ofAdd 1) pos
  obtain ⟨m, e, u⟩ := h.original.lag n ne
  have test := List.all_eq_true.mp bad.2 m (member e)
  simp only [accept h n onto v w pos u, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at test
  rw [value_eq u bad.1, sum_value h n onto v w]
  exact test

end ConductorDescent.Interval.Force
