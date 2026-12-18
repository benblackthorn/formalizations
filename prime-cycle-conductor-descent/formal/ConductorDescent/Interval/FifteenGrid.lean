module

public import ConductorDescent.Interval.FifteenCode
import ConductorDescent.Interval.PrimeCounts
import ConductorDescent.Interval.Parameters
import ConductorDescent.Interval.Alphabet
import ConductorDescent.Boundary.Roots

/-!
# Counting on the three-by-five grid

For a vanishing list of fifteenth roots, sum the eight unit powers
after dividing by one chosen root. They factor into the two geometric
sums with constant terms removed. Counting the sites in each coordinate
then determines the joint multiplicity.
-/

public section

namespace ConductorDescent.Interval.Fifteen

open Boundary

variable {I : Type} [Fintype I] {ξ : ℂ}

/-- The number of occurrences with both specified coordinates. -/
@[expose]
def joint (W : I → Fin 3) (U : I → Fin 5) (a : Fin 3) (b : Fin 5) : ℕ :=
  (Finset.univ.filter fun x => W x = a ∧ U x = b).card

private theorem reduced_sum {n : ℕ} {z : ℂ} (hz : z ∈ roots (n + 1)) :
    (∑ i : Fin n, z ^ (i.val + 1)) = (if z = 1 then ((n + 1 : ℕ) : ℂ) else 0) - 1 := by
  have h := letter_sum hz
  rw [Finset.sum_range_succ', pow_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun i => z ^ (i + 1)) n).trans (eq_sub_of_add_eq h)

private theorem vanish (R : I → ℂ) (row : IsRow 15 R) (van : rowSum R = 0) :
    ∑ x, (∑ i : Fin 2, (R x ^ 10) ^ (i.val + 1)) *
      (∑ j : Fin 4, (R x ^ 6) ^ (j.val + 1)) = 0 := by
  have units : ∀ i : Fin 2, ∀ j : Fin 4, Nat.Coprime (10 * (i.val + 1) + 6 * (j.val + 1)) 15 :=
    by decide
  have zero (i : Fin 2) (j : Fin 4) :
      ∑ x, (R x ^ 10) ^ (i.val + 1) * (R x ^ 6) ^ (j.val + 1) = 0 := by
    simp only [← pow_mul, ← pow_add]
    simpa using sum_pow (by decide : 0 < 15) (units i j) row (s := 0) (by simpa using van)
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => zero i j

private theorem ratio_test {m p : ℕ} {τ z w : ℂ} {a b : Fin p}
    (root : IsPrimitiveRoot τ p) (nz : w ≠ 0) (left : z ^ m = τ ^ a.val)
    (right : w ^ m = τ ^ b.val) :
    (z / w) ^ m ∈ roots p ∧ ((z / w) ^ m = 1 ↔ a = b) := by
  rw [div_pow]
  refine ⟨?_, ?_⟩
  · rw [left, right]
    exact root_div (letter_pow root.pow_eq_one) (letter_pow root.pow_eq_one)
  · rw [div_eq_one_iff_eq (pow_ne_zero _ nz), left, right]
    exact ⟨fun e => Fin.ext (root.pow_inj a.isLt b.isLt e), by rintro rfl; rfl⟩

/-- Orthogonality for the eight common powers coprime to fifteen. -/
theorem grid (h : IsPrimitiveRoot ξ 15) (W : I → Fin 3) (U : I → Fin 5)
    (van : rowSum (fun x => letter ξ (W x) (U x)) = 0) (a : Fin 3) (b : Fin 5) :
    15 * joint W U a b + Fintype.card I = 3 * Eight.counts W a + 5 * Eight.counts U b := by
  let R := fun x => letter ξ (W x) (U x) / letter ξ a b
  have row : IsRow 15 R := fun _ => root_div (letter_root h _ _) (letter_root h a b)
  have total : rowSum R = 0 := by
    simp only [R, rowSum, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_eq_zero_of_left van _
  have both := vanish R row total
  have nz := letter_ne_zero (by decide : 15 ≠ 0) (letter_root h a b)
  have point (x) :
      (∑ i : Fin 2, (R x ^ 10) ^ (i.val + 1)) * (∑ j : Fin 4, (R x ^ 6) ^ (j.val + 1)) =
      15 * (if W x = a ∧ U x = b then (1 : ℂ) else 0) + 1 -
        (3 * (if W x = a then 1 else 0) + 5 * (if U x = b then 1 else 0)) := by
    obtain ⟨h3, eq3⟩ := ratio_test (h.pow (by decide) rfl : IsPrimitiveRoot (ξ ^ 5) 3) nz
      (first_coordinate h (W x) (U x)) (first_coordinate h a b)
    have root5 : IsPrimitiveRoot (ξ ^ 6) 5 := by
      have r := (h.pow (by decide) rfl : IsPrimitiveRoot (ξ ^ 3) 5).pow_of_coprime 2 (by decide)
      rw [← pow_mul] at r
      exact r
    obtain ⟨h5, eq5⟩ := ratio_test root5 nz
      (second_coordinate h (W x) (U x)) (second_coordinate h a b)
    rw [reduced_sum (n := 2) h3, reduced_sum (n := 4) h5]
    simp only [eq3, eq5]
    by_cases ha : W x = a <;> by_cases hb : U x = b <;> norm_num [ha, hb]
  simp only [point, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at both
  apply Nat.cast_injective (R := ℂ)
  simpa [joint, Eight.counts] using sub_eq_zero.mp both

end ConductorDescent.Interval.Fifteen
