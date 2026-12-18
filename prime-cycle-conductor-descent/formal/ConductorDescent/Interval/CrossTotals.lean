module

public import ConductorDescent.Interval.Crossings

/-!
# Counting over all right lags

The average crossing count already excludes several parity splits.
The support of size p cannot attain its full size off the identity,
on average, whereas a set of size 3p has fewer than p crossings
at every lag.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {S T : Finset G}

/-- Both p and twice p are coprime to the group order. -/
theorem end_coprime (n : Fintype.card G = 4 * p - 1) :
    p.Coprime (Fintype.card G) ∧ (2 * p).Coprime (Fintype.card G) := by
  have pos := Fintype.card_pos (α := G)
  have next : 2 * (2 * p) = Fintype.card G + 1 := by omega
  have cop : (2 * p).Coprime (Fintype.card G) := by
    have both : Nat.gcd (2 * p) (Fintype.card G) ∣ Fintype.card G + 1 :=
      next ▸ (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp both)
  exact ⟨(Nat.coprime_mul_iff_left.mp cop).2, cop⟩

theorem cross_small {d : ℕ} (h : p ∣ d) (lt : d < 2 * p) :
    d = 0 ∨ d = p := by
  obtain ⟨k, rfl⟩ := h
  have bound : k < 2 := by
    by_contra! bad
    exact lt.not_ge (by rw [mul_comm]; exact Nat.mul_le_mul_left _ bad)
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp

private theorem lone_small (lo : 2 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (size : S.card = p) (dvd : ∀ t, p ∣ cross S t) : False := by
  have cop : S.card.Coprime (Fintype.card G) := size ▸ (end_coprime n).1
  have full (t : G) : cross S t = if t = 1 then 0 else p := by
    split
    · subst t; exact cross_one _
    · have pos := cross_pos cop (t := t) (by assumption)
      have bound := cross_bound S t
      have low := Nat.le_of_dvd pos (dvd t)
      omega
  have total := cross_sum S
  simp only [full, size, n] at total
  have co : (∑ t : G, if t = 1 then 0 else p) = (Fintype.card G - 1) * p := by
    rw [← sum_erase_add _ _ (mem_univ (1 : G))]
    rw [sum_congr rfl (fun t ht => ite_eq_right (mem_erase.mp ht).1)]
    simp [card_erase_of_mem]
  rw [co, n, mul_comm p] at total
  have eq := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) total
  omega

theorem lone_three (lo : 2 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (size : S.card = 3 * p) (dvd : ∀ t, p ∣ cross S t) : False := by
  have zero (t : G) : cross S t = 0 := by
    by_contra! nz
    have low := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (dvd t)
    have bound := cross_bound S t
    omega
  have total := cross_sum S
  rw [sum_eq_zero (fun t _ => zero t)] at total
  exact (Nat.mul_pos (by omega : 0 < S.card)
    (by omega : 0 < Fintype.card G - S.card)).ne' total.symm

theorem one_row_even (lo : 2 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (size : S.card = 0) (cases : T.card = p ∨ T.card = 3 * p)
    (dvd : ∀ t, p ∣ cross S t + cross T t) : False := by
  have h (t) : p ∣ cross T t := by
    have e : cross S t = 0 := by have := cross_bound S t; omega
    simpa only [e, zero_add] using dvd t
  rcases cases with h1 | h3
  · exact lone_small lo n h1 h
  · exact lone_three lo n h3 h

theorem both_large (lo : 3 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (cases : S.card = p ∨ S.card = 3 * p) (size : T.card = 3 * p)
    (dvd : ∀ t, p ∣ cross S t + cross T t) : False := by
  have upper (t) : cross S t + cross T t ≤ p := by
    have low := cross_bound S t
    have high := cross_bound T t
    exact (cross_small (dvd t) (by omega)).elim (by omega) (by omega)
  have h := sum_le_sum (s := univ) (fun t _ => upper t)
  rw [sum_add_distrib, cross_sum, cross_sum, sum_const, card_univ, smul_eq_mul] at h
  have u : Fintype.card G - T.card + 1 = p := by omega
  have nl : Fintype.card G + 1 = 4 * p := by omega
  have ls : 3 * p * (Fintype.card G - T.card) ≤ S.card * (Fintype.card G - S.card) := by
    rcases cases with one | three
    · have v : Fintype.card G - S.card + 1 = 3 * p := by omega
      nlinarith
    · rw [three, ← size]
  nlinarith

end ConductorDescent.Interval
