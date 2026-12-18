module

public import ConductorDescent.Further.Matrix.Factors

/-!
# A parity saving in the expansion

An odd determinant has an odd term. Both factors of that term miss the
power of two bounding their absolute values, provided the exponents
are positive.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {d : ℤ} {n a b : ℕ}


theorem abs_limit {z : ℤ} (h : |z| ≤ 2 ^ a) : z.natAbs ≤ 2 ^ a := by
  have t : (z.natAbs : ℤ) ≤ 2 ^ a := by rwa [Int.natCast_natAbs]
  exact_mod_cast t

theorem odd_limit {z : ℤ} (h : |z| ≤ 2 ^ a) (ha : 1 ≤ a) (odd : ¬Even z) :
    z.natAbs ≤ 2 ^ a - 1 := by
  have t := Nat.odd_iff.mp (Int.not_even_iff_odd.mp odd).natAbs
  have e := Nat.even_iff.mp (show Even (2 ^ a : ℕ) from Nat.even_pow.mpr ⟨by decide, by omega⟩)
  have := abs_limit h
  omega

theorem Factors.size (h : Factors d n a b) : d.natAbs ≤ n * 2 ^ (a+b) := by
  obtain ⟨x, y, X, Y, rfl⟩ := h
  refine (Int.natAbs_sum_le _ _).trans ?_
  have term (i : Fin n) : (x i * y i).natAbs ≤ 2 ^ (a+b) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (abs_limit (X i)) (abs_limit (Y i))
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (x i * y i).natAbs)
    (2 ^ (a+b)) (fun i _ => term i)

theorem Factors.one_odd (h : Factors d n a b) (odd : ¬Even d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    d.natAbs ≤ (n - 1) * 2 ^ (a+b) + (2 ^ a - 1) * (2 ^ b - 1) := by
  obtain ⟨x, y, X, Y, rfl⟩ := h
  have one : ∃ i, ¬ Even (x i * y i) := by
    by_contra! all
    exact odd (even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ => even_iff_two_dvd.mp (all i)))
  obtain ⟨i, hi⟩ := one
  have good : (x i * y i).natAbs ≤ (2 ^ a - 1) * (2 ^ b - 1) := by
    rw [Int.natAbs_mul]
    rw [Int.even_mul, not_or] at hi
    exact Nat.mul_le_mul (odd_limit (X i) ha hi.1) (odd_limit (Y i) hb hi.2)
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [← Finset.sum_erase_add _ (fun j => (x j * y j).natAbs) (Finset.mem_univ i)]
  refine Nat.add_le_add ?_ good
  have bound (j : Fin n) : (x j * y j).natAbs ≤ 2 ^ (a+b) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (abs_limit (X j)) (abs_limit (Y j))
  simpa [Finset.card_erase_of_mem] using Finset.sum_le_card_nsmul (Finset.univ.erase i)
    (fun j => (x j * y j).natAbs) (2 ^ (a+b)) (fun j _ => bound j)

end ConductorDescent.Further.Minors
