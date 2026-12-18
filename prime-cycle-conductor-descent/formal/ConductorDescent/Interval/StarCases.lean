module

public import ConductorDescent.Interval.GramOverlap
import ConductorDescent.Interval.StarSize
import ConductorDescent.Interval.GramCross
import ConductorDescent.Interval.SingleCuts

/-!
# The two mixed crossing problems at order twenty-seven

Degrees summing to eight are impossible. Degrees summing to ten
force the component of the identity to have order nine.
-/

public section

namespace ConductorDescent.Interval.Star

universe u v

open Boundary Finset Gram Gram.Data
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {S T : Finset G}

private theorem choices (n : Fintype.card G = 27)
    (cases : (S.card = 7 ∧ T.card = 14) ∨ (S.card = 14 ∧ T.card = 21))
    (dv : ∀ t, 7 ∣ cross S t + cross T t) (t : G) (ne : t ≠ 1) :
    cross S t + cross T t = 7 ∨ cross S t + cross T t = 14 := by
  have cop : S.card.Coprime (Fintype.card G) := by
    rw [n]
    rcases cases with h | h <;> rw [h.1] <;> decide
  have := cross_pos cop ne
  have := cross_bound S t
  have := cross_bound T t
  have := dv t
  omega

theorem no_mixed (n : Fintype.card G = 27) (s : S.card = 7) (t : T.card = 14)
    (dv : ∀ x, 7 ∣ cross S x + cross T x) : False := by
  obtain ⟨a, b, pos, le, sum, _, prod⟩ := cross_factors (p := 7) (R := 8)
    (by decide) (by decide) (choices n (.inl ⟨s, t⟩) dv)
    (by rw [n, s, t]) (by rw [s, n]; decide)
  rw [n] at prod
  have test : ∀ j : Fin 9, 0 < j.val → j.val ≤ 4 → ¬ j.val * (8 - j.val) ∣ 27 := by decide
  exact test ⟨a, by omega⟩ pos (show a ≤ 4 by omega) (by
    change a * (8 - a) ∣ 27
    rwa [show 8 - a = b by omega])

theorem grouped (n : Fintype.card G = 27) (s : S.card = 14) (t : T.card = 21)
    (dv : ∀ x, 7 ∣ cross S x + cross T x) :
    ∃ f : G → ℤ, Fintype.card (component f) = 9 ∧ (∑ x, f x) = 10 ∧
      ∀ x, 7 * f x + (cross S x : ℤ) + cross T x = 14 := by
  let f := fun x : G => (if x = 1 then 2 else if cross S x + cross T x = 7 then 1 else 0 : ℤ)
  have per (x) : 7 * f x + (cross S x : ℤ) + cross T x = 14 := by
    by_cases e : x = 1
    · simp [e, f, cross_one]
    have := choices n (.inr ⟨s, t⟩) dv x e
    simp only [f, ite_eq_right e]
    split <;> omega
  have total : (∑ x, f x) = (10 : ℕ) :=
    row_sum (S := S) (T := T) (p := 7) (R := 10)
      (by decide) (by intro x; have := per x; omega) (by rw [n, s, t])
  have sym (x) : f x⁻¹ = f x := by
    have reverse (U : Finset G) : cross U x⁻¹ = cross U x := by
      have h := cross_add_overlap U x⁻¹
      rw [cuts_inv] at h
      exact Nat.add_right_cancel (h.trans (cross_add_overlap U x).symm)
    simp only [f, inv_eq_one, reverse]
  have eq (x) : ((7 : ℕ) : ℤ) * f x = -21 + (cuts S S x : ℤ) + cuts T T x := by
    have := per x
    have := cross_add_overlap S x
    have := cross_add_overlap T x
    omega
  have off (x) (e : x ≠ 1) : f x = 0 ∨ f x = 1 := by
    simp only [f, ite_eq_right e]
    split <;> simp
  obtain ⟨A, high⟩ := overlap_data (by decide) (by decide) (by simp [f]) off sym total eq
    (by rw [s, n]; decide)
  exact ⟨f, size A high (n ▸ component_card _), total, per⟩

end ConductorDescent.Interval.Star
