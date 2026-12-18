module

public import ConductorDescent.Interval.Crossings
import ConductorDescent.Interval.CrossTotals
import ConductorDescent.Interval.GramCases

/-!
# Elimination of all nonzero cuts at three slots

The total number of crossings rules out a pair of positive supports
as soon as the larger has size twice the prime. The symmetric case
is the three-slot application of the Gram bound.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {S T : Finset G}

private theorem lone (lo : 5 ≤ p) (n : Fintype.card G = 3 * p - 1)
    (size : T.card = p ∨ T.card = 2 * p) (dv : ∀ t, p ∣ cross T t) : False := by
  rcases size with h | h
  · have cop : T.card.Coprime (Fintype.card G) := by
      rw [h]
      have both : Nat.gcd p (Fintype.card G) ∣ Fintype.card G + 1 :=
        (show 3 * p = Fintype.card G + 1 by omega) ▸
          (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
      exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp both)
    have full (t : G) : cross T t = if t = 1 then 0 else p := by
      split
      · subst t; exact cross_one _
      · have low := Nat.le_of_dvd (cross_pos cop (t := t) (by assumption)) (dv t)
        have bound := cross_bound T t
        omega
    have sum := cross_sum T
    rw [← sum_erase_add _ _ (mem_univ (1 : G)), cross_one, add_zero] at sum
    rw [sum_congr rfl (fun t ht => (full t).trans (ite_eq_right (mem_erase.mp ht).1)),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul, h, mul_comm p] at sum
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) sum
    omega
  have zero (t : G) : cross T t = 0 := by
    have := cross_bound T t
    exact (cross_small (dv t) (by omega)).resolve_right (by omega)
  have total := cross_sum T
  rw [sum_eq_zero (fun t _ => zero t)] at total
  exact (Nat.mul_pos (by omega : 0 < T.card)
    (by omega : 0 < Fintype.card G - T.card)).ne' total.symm

private theorem large (lo : 5 ≤ p) (n : Fintype.card G = 3 * p - 1)
    (x : S.card = p ∨ S.card = 2 * p) (y : T.card = 2 * p)
    (dv : ∀ t, p ∣ cross S t + cross T t) : False := by
  have upper (t) : cross S t + cross T t ≤ p := by
    have := cross_bound S t
    have := cross_bound T t
    exact (cross_small (dv t) (by omega)).elim (by omega) (by omega)
  have h := sum_le_sum (s := univ) (fun t _ => upper t)
  rw [sum_add_distrib, cross_sum, cross_sum, sum_const, card_univ, smul_eq_mul] at h
  have e : Fintype.card G + 1 = 3 * p := by omega
  have s := Nat.sub_add_cancel (by omega : S.card ≤ Fintype.card G)
  have t := Nat.sub_add_cancel (by omega : T.card ≤ Fintype.card G)
  rcases x with u | u <;> rw [u, y] at h <;> rw [u] at s <;> rw [y] at t <;> nlinarith

theorem three_cross (lo : 5 ≤ p) (n : Fintype.card G = 3 * p - 1)
    (x : S.card = 0 ∨ S.card = p ∨ S.card = 2 * p)
    (y : T.card = p ∨ T.card = 2 * p) (le : S.card ≤ T.card)
    (dv : ∀ t, p ∣ cross S t + cross T t) : False := by
  rcases x with zero | x
  · apply lone lo n y
    intro t
    have e : cross S t = 0 := by have := cross_bound S t; omega
    simpa only [e, zero_add] using dv t
  rcases y with small | big
  · exact Gram.no_symmetric (by omega) (.inl n) (by omega) small dv
  exact large lo n x big dv

end ConductorDescent.Interval.Labels
