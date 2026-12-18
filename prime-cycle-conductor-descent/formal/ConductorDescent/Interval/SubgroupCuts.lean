module

public import ConductorDescent.Interval.SquareCuts

/-!
# Equality on every subgroup

Pair the positive and negative deviations from 2p away from the
identity using squaring. Their sums on the whole group agree. The
pairing must therefore be exact, even when restricted to a subgroup.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {S T : Finset G}

private theorem sum_square (n : Fintype.card G = 4 * p - 1)
    (K : Finset G) (closed : ∀ t ∈ K, t ^ 2 ∈ K) (v : G → ℕ) :
    ∑ t ∈ K, v (t ^ 2) = ∑ t ∈ K, v t := by
  have eq : K.image (fun t => t ^ 2) = K := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr closed) ?_
    rw [card_image_of_injective _ (square_inj n)]
  exact (sum_image (square_inj n).injOn (f := v) (s := K)).symm.trans
    (congrArg (fun L => ∑ t ∈ L, v t) eq)

omit [Fintype G] in
private theorem sum_balance (d : G → ℕ) (p : ℕ) (zero : d 1 = 0)
    (K : Finset G) (unit : 1 ∈ K) :
    (∑ t ∈ K, d t) + 2 * p + (∑ t ∈ K, if t = 1 then 0 else 2 * p - d t) =
      K.card * (2 * p) + ∑ t ∈ K, (d t - 2 * p) := by
  have eq (t : G) :
      d t + (if t = 1 then 2 * p else 0) + (if t = 1 then 0 else 2 * p - d t) =
      2 * p + (d t - 2 * p) := by
    by_cases ht : t = 1
    · simp [ht, zero]
    · rw [ite_eq_right ht, ite_eq_right ht]
      omega
  have total := sum_congr (s₁ := K) rfl (fun t _ => eq t)
  simpa only [sum_add_distrib, sum_ite_eq_of_mem' _ _ _ unit, sum_const, smul_eq_mul]
    using total

private theorem global_total (n : Fintype.card G = 4 * p - 1)
    (a : S.card = 2 * p) (b : T.card = 2 * p) :
    (∑ t, (cross S t + cross T t)) + 2 * p = Fintype.card G * (2 * p) := by
  rw [sum_add_distrib, cross_sum, cross_sum, a, b]
  have pos := Fintype.card_pos (α := G)
  have eq : 2 * (Fintype.card G - 2 * p) + 1 = Fintype.card G := by omega
  nlinarith

/-- The pooled total is 2p per nonidentity element on any set of lags
containing one and closed under squaring. In particular this applies
on every subgroup, without requiring it to be normal. -/
theorem subgroup_total (n : Fintype.card G = 4 * p - 1)
    (a : S.card = 2 * p) (b : T.card = 2 * p)
    (dvd : ∀ t, p ∣ cross S t + cross T t)
    (K : Finset G) (unit : 1 ∈ K) (closed : ∀ t ∈ K, t ^ 2 ∈ K) :
    (∑ t ∈ K, (cross S t + cross T t)) + 2 * p = K.card * (2 * p) := by
  let d := fun t => cross S t + cross T t
  let low := fun t => if t = 1 then 0 else 2 * p - d t
  let high := fun t => d t - 2 * p
  have zero : d 1 = 0 := by simp [d, cross_one]
  have le (t : G) : high t ≤ low (t ^ 2) := by
    by_cases ht : t = 1
    · simp [ht, high, zero]
    have neq : t ^ 2 ≠ 1 := fun e => ht (square_inj n (e.trans (one_pow _).symm))
    dsimp only [high, low, d]
    rw [ite_eq_right neq]
    rcases crossing_three n a b dvd t ht with h | h | h
    · omega
    · omega
    · have drop := crossing_drop n a b dvd t ht h
      omega
  have all : (∑ t, high t) = ∑ t, low (t ^ 2) := by
    rw [sum_square n univ (fun _ _ => mem_univ _)]
    have total := sum_balance d p zero univ (mem_univ _)
    unfold d at total
    rw [card_univ, global_total n a b] at total
    exact (Nat.add_left_cancel total).symm
  have eq := (sum_eq_sum_iff_of_le (fun t _ => le t)).mp all
  have sub : (∑ t ∈ K, high t) = ∑ t ∈ K, low t :=
    (sum_congr rfl fun t _ => eq t (mem_univ _)).trans (sum_square n K closed low)
  have total := sum_balance d p zero K unit
  have result := Nat.add_right_cancel (total.trans (congrArg (K.card * (2 * p) + ·) sub))
  exact result

end ConductorDescent.Interval
