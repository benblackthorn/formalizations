module

public import ConductorDescent.Interval.DigitsBundle
import ConductorDescent.Interval.TranslateCuts

/-!
# Splitting a grade rectangle at a double slot

A block of fourteen sites, or thirteen with the mark
removed, first gives a seven-site summand. All remaining
sites give the second summand.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] {S T : Finset G} {i j x y : ℕ}

private theorem single (l : S.card + i = 7) (r : T.card + j = 7) (one : i + j ≤ 1) :
    UnitRect (cuts S T) (i + j) :=
  ⟨S, T, rfl, by unfold Nine.Punctured; omega⟩

omit [Group G] in
private theorem double (h : S.card + i = 14) (lo : i ≤ 1) :
    ∃ A B, A ∪ B = S ∧ Disjoint A B ∧ A.card = 7 ∧ B.card + i = 7 := by
  obtain ⟨B, sub, size⟩ := exists_subset_card_eq (s := S) (show 7 - i ≤ S.card by omega)
  exact ⟨S \ B, B, sdiff_union_of_subset sub, sdiff_disjoint, by
    rw [card_sdiff_of_subset sub]; omega, by omega⟩

theorem rectangle (l : S.card + i = x * 7) (r : T.card + j = y * 7) (one : i + j ≤ 1) :
    Bundle (cuts S T) (x * y) (i * y + j * x) := by
  constructor
  · intro e
    rcases Nat.mul_eq_zero.mp e with a | b
    · rw [a, zero_mul] at l
      rw [a, show i = 0 by omega, card_eq_zero.mp (show S.card = 0 by omega)]
      exact ⟨by simp, funext fun t => by simp [cuts]⟩
    rw [b, zero_mul] at r
    rw [b, show j = 0 by omega, card_eq_zero.mp (show T.card = 0 by omega)]
    exact ⟨by simp, funext fun t => by simp [cuts]⟩
  · intro e
    have hx := Nat.eq_one_of_dvd_one (show x ∣ 1 by rw [← e]; exact dvd_mul_right _ _)
    subst x
    rw [one_mul] at e
    subst y
    rw [mul_one, mul_one]
    exact single (by simpa using l) (by simpa using r) one
  intro e
  have both : (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
    have a : x ≠ 0 := by rintro rfl; simp at e
    have b : y ≠ 0 := by rintro rfl; simp at e
    by_cases u : x = 1
    · exact .inr ⟨u, by simpa [u] using e⟩
    have v : y = 1 := by
      by_contra bad
      have := Nat.mul_le_mul (show 2 ≤ x by omega) (show 2 ≤ y by omega)
      omega
    exact .inl ⟨by simpa [v] using e, v⟩
  rcases both with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨A, B, eq, dis, sa, sb⟩ := double l (by omega)
    refine ⟨cuts A T, cuts B T, 0 + j, i + j, ?_, by omega, single ?_ r ?_, single sb r one⟩
    · rw [← eq]
      exact funext (cuts_union dis T)
    · omega
    omega
  obtain ⟨A, B, eq, dis, sa, sb⟩ := double r (by omega)
  refine ⟨cuts S A, cuts S B, i + 0, i + j, ?_, by omega, single l ?_ ?_, single l sb one⟩
  · rw [← eq]
    exact funext (cuts_target dis S)
  · omega
  omega

end ConductorDescent.Interval.Digits
