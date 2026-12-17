module

public import PSWeakBuildData

/-! A common size bound for the two weak program constructions. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem record_budget {n t d s r q ℓ : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hn : (max r (s + 1) * (s + d + 2) ^ d + 2 * (s + 2)) * t ^ d ≤ n)
    (hq : q ≤ max r (s + 1)) (hℓ : ℓ ≤ t + 1 + s) :
    q * (ℓ + d) ^ d + 2 * ℓ ≤ n := by
  have scale (a : ℕ) : t + 1 + a ≤ (a + 2) * t := by
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right a ht
    omega
  have hbase : ℓ + d ≤ (s + d + 2) * t := by
    apply le_trans _ (scale (s + d))
    omega
  have hlength : ℓ ≤ (s + 2) * t ^ d :=
    (hℓ.trans (scale s)).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) t))
  rw [add_mul, mul_assoc, ← mul_pow, mul_assoc 2] at hn
  exact (Nat.add_le_add (Nat.mul_le_mul hq (Nat.pow_le_pow_left hbase d))
    (Nat.mul_le_mul_left 2 hlength)).trans hn

private theorem program_size_bound {n p e m t : ℕ} (hm : m ≤ 2 ^ p + 2 ^ e)
    (he : e ≤ p) (hp : p + 1 + t ≤ n) : m * 2 ^ t ≤ 2 ^ n := by
  have hsize : m ≤ 2 ^ (p + 1) := by
    rw [pow_succ, mul_two]
    exact hm.trans (Nat.add_le_add le_rfl (Nat.pow_le_pow_right Nat.two_pos he))
  calc
    m * 2 ^ t ≤ 2 ^ (p + 1) * 2 ^ t := Nat.mul_le_mul_right _ hsize
    _ = 2 ^ (p + 1 + t) := (pow_add _ _ _).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos hp

/-- Leaving one extra middle bit pays for the sum of the prefix and suffix sizes.
The same constant works for both approximation cases, including cubics. -/
theorem weak_program_upper_of_builds :
    WeakApproximation → WeakCombinationBuild → WeakSectionBuild → WeakProgramUpper := by
  intro approximation combine buildSection d b hd hb
  obtain ⟨s, r, _, _, B, hB, approximate⟩ := approximation d b hd hb
  refine ⟨max r (s + 1) * (s + d + 2) ^ d + 2 * (s + 2), s + 1, by omega, ?_⟩
  intro n t hn ht hbudget f
  rcases approximate n hn f with hlower | hmask
  · have hfit := record_budget hd ht hbudget (le_max_left _ _) (Nat.le_add_right (t + 1) s)
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show t + 1 ≤ n by omega)
    obtain ⟨m, P, hweak, herr, hsize⟩ := combine p (t + 1) d b r (eval f) hlower
    exact ⟨m, P, hweak, herr, program_size_bound hsize (by omega) (by omega)⟩
  · have hfit := record_budget hd ht hbudget (le_max_right _ _) le_rfl
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' (show t + 1 + s ≤ n by omega)
    rw [← Nat.add_assoc] at hp
    subst n
    obtain ⟨m, P, hweak, herr, hsize⟩ := buildSection p (t + 1) s d b B hB f hmask
    exact ⟨m, P, hweak, herr, program_size_bound hsize (by omega) (by omega)⟩

end PolynomialSums
