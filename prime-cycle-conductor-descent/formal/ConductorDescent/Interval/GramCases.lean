module

public import ConductorDescent.Interval.Crossings
import ConductorDescent.Interval.GramCross
import ConductorDescent.Interval.GramArithmetic
import ConductorDescent.Interval.CrossTotals

/-!
# Excluding three parity splits

An odd support of size p or 2p has a positive crossing count
at every nonidentity lag. For the indicated splits the sum of
the two counts is less than three times p. Its divisibility by p
then forces exactly the alternatives of the Gram theorem.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {S T : Finset G}

private theorem two_choices (cop : S.card.Coprime (Fintype.card G))
    (dvd : ∀ t, p ∣ cross S t + cross T t)
    (bound : ∀ t, cross S t + cross T t < 3 * p)
    (t : G) (ht : t ≠ 1) :
    cross S t + cross T t = p ∨ cross S t + cross T t = 2 * p := by
  obtain ⟨k, eq⟩ := dvd t
  have pos := cross_pos cop ht
  have small : k < 3 := by
    by_contra! bad
    apply (bound t).not_ge
    rw [eq, mul_comm p]
    exact Nat.mul_le_mul_right p bad
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl <;> omega

/-- The split with odd supports of size p in both rows fails at either length. -/
theorem no_symmetric (lo : 3 ≤ p)
    (n : Fintype.card G = 3 * p - 1 ∨ 5 ≤ p ∧ Fintype.card G = 4 * p - 1)
    (s : S.card = p) (t : T.card = p) (dvd : ∀ g, p ∣ cross S g + cross T g) : False := by
  have cop : S.card.Coprime (Fintype.card G) := by
    rw [s]
    rcases n with h | h
    · have e : 3 * p = Fintype.card G + 1 := by omega
      have next : Nat.gcd p (Fintype.card G) ∣ Fintype.card G + 1 :=
        e ▸ (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
      exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp next)
    exact (end_coprime h.2).1
  have choices := two_choices cop dvd (fun g => by
    have := cross_bound S g
    have := cross_bound T g
    omega)
  have total : p * (2 * p) + S.card * (Fintype.card G - S.card) +
      T.card * (Fintype.card G - T.card) = Fintype.card G * (2 * p) := by
    rw [s, t]
    nlinarith [Nat.sub_add_cancel (by omega : p ≤ Fintype.card G)]
  obtain ⟨a, b, pos, order, add, co, dv⟩ := cross_factors (by omega) (by omega) choices total cop
  exact no_twice lo n pos order add co dv

/-- Neither mixed split can give the crossing counts required at the endpoint. -/
theorem no_asymmetric (lo : 11 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (odd : Odd p)
    (sz : (S.card = p ∧ T.card = 2 * p) ∨ (S.card = 2 * p ∧ T.card = 3 * p))
    (dvd : ∀ g, p ∣ cross S g + cross T g) : False := by
  have cop : S.card.Coprime (Fintype.card G) := by
    rcases sz with h | h
    · rw [h.1]; exact (end_coprime n).1
    · rw [h.1]; exact (end_coprime n).2
  have choices := two_choices cop dvd (fun g => by
    have := cross_bound S g
    have := cross_bound T g
    omega)
  let R := if S.card = p then p + 1 else p + 3
  have opts : R = p + 1 ∨ R = p + 3 := by unfold R; split <;> simp
  have total : p * R + S.card * (Fintype.card G - S.card) +
      T.card * (Fintype.card G - T.card) = Fintype.card G * (2 * p) := by
    have e : Fintype.card G + 1 = 4 * p := by omega
    have h := Nat.sub_add_cancel (by omega : S.card ≤ Fintype.card G)
    have k := Nat.sub_add_cancel (by omega : T.card ≤ Fintype.card G)
    unfold R
    rcases sz with x | x
    · rw [x.1] at h
      rw [x.2] at k
      rw [x.1, x.2, ite_eq_left rfl]
      nlinarith
    · rw [x.1] at h
      rw [x.2] at k
      rw [x.1, x.2, ite_eq_right (by omega : 2 * p ≠ p)]
      nlinarith
  obtain ⟨a, b, pos, order, add, co, dv⟩ := cross_factors (by omega) (by omega) choices total cop
  exact no_near lo n odd pos order (by omega) co dv

end ConductorDescent.Interval.Gram
