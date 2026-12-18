module

public import ConductorDescent.Interval.ShapeForms

/-!
# Aligning the two rows with distinct magnitudes

Match the three partners. Two of the three signs coincide, so
a common reversal of the second row makes at least two entries
agree exactly.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q : ℕ} {a b : Fin 3 → Label k}

private theorem aligned (h : Failure p q a b) (u : Simple a)
    (x : b 0 = a 0) (y : b 1 = a 1) (z : Same (b 2) (a 2)) :
    Arranged k p q := by
  have three : Three (a 0) (a 1) (a 2) :=
    ⟨(h.paired (.inl 0)).1, (h.paired (.inl 1)).1, (h.paired (.inl 2)).1,
      fun e => absurd (u _ _ e) (by decide), fun e => absurd (u _ _ e) (by decide),
      fun e => absurd (u _ _ e) (by decide)⟩
  rw [row_eq a, row_eq b, x, y] at h
  rcases z with e | e
  · rw [e] at h
    exact ⟨.aligned false, _, _, _, three, h⟩
  rw [e] at h
  exact ⟨.aligned true, _, _, _, three, h⟩

private theorem alike (s : Fin 3 → Bool) : ∃ i j, i ≠ j ∧ s i = s j := by
  by_cases x : s 0 = s 1
  · exact ⟨0, 1, by decide, x⟩
  by_cases y : s 1 = s 2
  · exact ⟨1, 2, by decide, y⟩
  exact ⟨0, 2, by decide, by cases h : s 1 <;> simp [h] at x y <;> simp [x, y]⟩

theorem distinct (h : Failure p q a b) (u : Simple a) : Arranged k p q := by
  obtain ⟨σ, matchings⟩ := u.across h.paired
  have sign (i) : ∃ s : Bool, b (σ i) = if s then -a i else a i := by
    rcases matchings i with eq | eq
    · exact ⟨false, eq⟩
    exact ⟨true, eq⟩
  choose s hs using sign
  obtain ⟨i, j, ne, same⟩ := alike s
  obtain ⟨τ, one, two⟩ := pick ne
  apply aligned ((h.turn_left τ false).turn_right (τ.trans σ) (s i))
  · exact fun l m e => τ.injective (u _ _ e)
  · cases hi : s i <;> simp [turn, one, hs, hi]
  · rw [same]
    cases hj : s j <;> simp [turn, two, hs, hj]
  cases hi : s i
  · exact matchings _
  exact (Same.neg _).trans (matchings _)

end ConductorDescent.Interval.Shape
