module

public import ConductorDescent.Interval.Upper.EdgeTotals
public import ConductorDescent.Interval.TimePowers

/-!
# A lower bound for each nonidentity direction

Suppose each nonidentity lag uses j outside cycles with the same
projected labels, and 3j < r. With no full edge at a given nonidentity
label we need at least 3j singleton edges. With one full edge, some
lag must fit an extra r-cycle, requiring at least j singleton edges.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}

variable [Group G]

theorem price {d e : ℕ} (pos : 0 < r) (many : 3 * j < r)
    (small : Fintype.card G = 3 * r + 1) (f : G → ℕ) (zero : f 1 = 0)
    (total : ∑ t, f t = r * (r * d + e)) (cap : ∀ t, f t ≤ r * d + e)
    (lag : ∀ t, t ≠ 1 → ∃ m, f t = j + r * m) : 2 * j ≤ j * d + e := by
  classical
  let S := univ.erase (1 : G)
  have card : S.card = 3 * r := by simp [S, small]
  have all : ∑ t ∈ S, f t = r * (r * d + e) := by
    rw [← add_sum_erase _ f (mem_univ (1 : G)), zero, zero_add] at total
    exact total
  by_contra! bad
  have few : d < 2 := by
    by_contra! two
    have := Nat.mul_le_mul_left j two
    omega
  have factor : ∑ _t ∈ S, j = r * (3 * j) := by
    rw [sum_const, card, smul_eq_mul, mul_comm 3 r, mul_assoc]
  rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
  · have low : ∑ _t ∈ S, j ≤ ∑ t ∈ S, f t := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨m, eq⟩ := lag t (mem_erase.mp ht).1
      omega
    rw [factor, all, mul_zero, zero_add] at low
    have := Nat.le_of_mul_le_mul_left low pos
    omega
  have eq : ∑ t ∈ S, f t = ∑ _t ∈ S, j := by
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨m, val⟩ := lag t (mem_erase.mp ht).1
    by_cases h : m = 0
    · simpa [h] using val
    have := Nat.mul_le_mul_left r (Nat.one_le_iff_ne_zero.mpr h)
    have := cap t
    omega
  rw [factor, all] at eq
  have := Nat.eq_of_mul_eq_mul_left pos eq
  omega

end ConductorDescent.Interval.Upper
