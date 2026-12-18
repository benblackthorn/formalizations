module

public import ConductorDescent.Interval.Crossings
import ConductorDescent.Interval.GramOverlap
import ConductorDescent.Interval.SingleCuts

/-!
# Degree factorization for two crossing counts

If the total number of crossings is p or twice p away from the
identity, subtracting that count divided by p from two gives
an integral Gram matrix. Its row sum follows by counting all
crossings, without taking a Fourier transform.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {S T : Finset G} {p R : ℕ}

theorem row_sum {f : G → ℤ} (hp : 0 < p)
    (identity : ∀ t, (p : ℤ) * f t + (cross S t : ℤ) + cross T t = 2 * p)
    (total : p * R + S.card * (Fintype.card G - S.card) +
      T.card * (Fintype.card G - T.card) = Fintype.card G * (2 * p)) :
    ∑ t, f t = R := by
  have sum := sum_congr (s₁ := univ) rfl (fun t _ => identity t)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    cross_sum, cross_sum, sum_const, card_univ, nsmul_eq_mul] at sum
  have tr := congrArg Nat.cast (α := ℕ) (β := ℤ) total
  simp only [Nat.cast_add, Nat.cast_mul (Fintype.card G), Nat.cast_mul p, Nat.cast_ofNat,
    Nat.cast_mul 2] at tr
  exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0)
    (add_right_cancel (add_right_cancel (sum.trans tr.symm)))

/-- The two degrees forced by the allowed off-identity crossing counts. -/
theorem cross_factors (hp : 0 < p) (hr : 4 < R)
    (cases : ∀ t, t ≠ 1 → cross S t + cross T t = p ∨ cross S t + cross T t = 2 * p)
    (total : p * R + S.card * (Fintype.card G - S.card) +
      T.card * (Fintype.card G - T.card) = Fintype.card G * (2 * p))
    (cop : S.card.Coprime (Fintype.card G)) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b = R ∧ a.Coprime b ∧ a * b ∣ Fintype.card G := by
  let f : G → ℤ := fun t => if t = 1 then 2 else if cross S t + cross T t = p then 1 else 0
  have identity (t) : (p : ℤ) * f t + (cross S t : ℤ) + cross T t = 2 * p := by
    by_cases h : t = 1
    · subst t
      simp [f, cross_one, mul_comm]
    have opts := cases t h
    simp only [f, ite_eq_right h]
    split <;> omega
  refine overlap_factors (f := f) (S := S) (T := T)
    (k := 2 * p - (S.card : ℤ) - T.card) hp hr (by simp [f]) ?_ ?_
    (row_sum hp identity total) ?_ cop
  · intro t ht
    simp only [f, ite_eq_right ht]
    split <;> simp
  · have reverse (U : Finset G) (t : G) : cross U t⁻¹ = cross U t := by
      have h := cross_add_overlap U t⁻¹
      rw [cuts_inv] at h
      exact Nat.add_right_cancel (h.trans (cross_add_overlap U t).symm)
    intro t
    simp only [f, inv_eq_one, reverse]
  · intro t
    have a := cross_add_overlap S t
    have b := cross_add_overlap T t
    have c := identity t
    omega

end ConductorDescent.Interval.Gram
