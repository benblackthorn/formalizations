module

public import ConductorDescent.Interval.CrossTotals
public import ConductorDescent.Interval.ParityCuts

/-!
# The square of an extremal crossing lag

A triangle of binary indicators has at most two changes. At order 4p − 1,
suppose both sets of odd sites have size 2p and every pooled crossing count
is divisible by p. A lag with 3p crossings then has just p at its square.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {S T : Finset G}

/-- Squaring has an explicit left inverse, even without commutativity. -/
theorem square_inj (n : Fintype.card G = 4 * p - 1) :
    Function.Injective (fun x : G => x ^ 2) := by
  have pos := Fintype.card_pos (α := G)
  have back : Function.LeftInverse (fun x : G => x ^ (2 * p)) (fun x => x ^ 2) := by
    intro x
    dsimp only
    rw [← pow_mul, show 2 * (2 * p) = Fintype.card G + 1 by omega,
      pow_succ, pow_card_eq_one, one_mul]
  exact back.injective

private theorem changes (S : Finset G) (t : G) :
    2 * cross S t = ∑ x, if x ∈ S ↔ x * t ∈ S then 0 else 1 := by
  rw [two_mul]
  conv_lhs => lhs; rw [← cross_compl]
  rw [cross_indicator, cross_indicator, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ S <;> by_cases g : x * t ∈ S <;> simp [h, g]

/-- Count changes around the triangle with vertices x, xt and xt². -/
theorem crossing_triangle (S : Finset G) (t : G) :
    2 * cross S t + cross S (t ^ 2) ≤ Fintype.card G := by
  let d (x) := if x ∈ S ↔ x * t ∈ S then (0 : ℕ) else 1
  let e (x) := if x ∈ S ↔ x * t ^ 2 ∈ S then (0 : ℕ) else 1
  have point (x : G) : d x + d (x * t) + e x ≤ 2 := by
    by_cases a : x ∈ S <;> by_cases b : x * t ∈ S <;> by_cases c : x * t * t ∈ S <;>
      simp [d, e, sq, ← mul_assoc, a, b, c]
  have bound := sum_le_sum (s := univ) (fun x _ => point x)
  have shift : (∑ x, d (x * t)) = ∑ x, d x := Equiv.sum_comp (Equiv.mulRight t) d
  rw [sum_add_distrib, sum_add_distrib, shift, sum_const, card_univ, smul_eq_mul] at bound
  have u : 2 * cross S t = ∑ x, d x := changes S t
  have v : 2 * cross S (t ^ 2) = ∑ x, e x := changes S _
  omega

/-- The three possible values of the total at a nonidentity lag. -/
theorem crossing_three (n : Fintype.card G = 4 * p - 1)
    (a : S.card = 2 * p) (b : T.card = 2 * p)
    (dvd : ∀ t, p ∣ cross S t + cross T t) (t : G) (ht : t ≠ 1) :
    cross S t + cross T t = p ∨ cross S t + cross T t = 2 * p ∨
      cross S t + cross T t = 3 * p := by
  have low := cross_pos (S := S) (a ▸ (end_coprime n).2) ht
  have up := cross_bound S t
  have up' := cross_bound T t
  obtain ⟨k, h⟩ := dvd t
  have lt : k < 4 := by
    by_contra! bad
    have := Nat.mul_le_mul_left p bad
    omega
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl <;>
    omega

/-- Pooled crossings drop from 3p to p under squaring. -/
theorem crossing_drop (n : Fintype.card G = 4 * p - 1)
    (a : S.card = 2 * p) (b : T.card = 2 * p)
    (dvd : ∀ t, p ∣ cross S t + cross T t) (t : G) (ht : t ≠ 1)
    (high : cross S t + cross T t = 3 * p) :
    cross S (t ^ 2) + cross T (t ^ 2) = p := by
  have neq : t ^ 2 ≠ 1 := fun e => ht (square_inj n (e.trans (one_pow _).symm))
  have values := crossing_three n a b dvd (t ^ 2) neq
  have s := crossing_triangle S t
  have u := crossing_triangle T t
  omega

end ConductorDescent.Interval
