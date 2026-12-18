module

public import ConductorDescent.Statements.Pairs
import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Parameters
import ConductorDescent.SmallNorm.PrimeStep
import ConductorDescent.SmallNorm.RelativePowers

/-!
# A squarefree alphabet for squared modulus two

Remove prime factors from the quotient by the greatest common divisor
with 105. Each such prime either occurs at least twice or exceeds seven.
The final sum cannot be an integer, since two is not a square modulo three.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k : ℕ} {z : ℂ}

/-- The integral span of the first roots of unity consists of integers. -/
theorem integer_sum (hz : z ∈ AddSubgroup.closure (roots 1)) : ∃ a : ℤ, z = a := by
  induction hz using AddSubgroup.closure_induction with
  | mem a ha => exact ⟨1, by simpa [roots] using ha⟩
  | zero => exact ⟨0, Int.cast_zero.symm⟩
  | add a b _ _ ia ib =>
    obtain ⟨x, rfl⟩ := ia
    obtain ⟨y, rfl⟩ := ib
    exact ⟨x + y, (Int.cast_add _ _).symm⟩
  | neg a _ ia =>
    obtain ⟨x, rfl⟩ := ia
    exact ⟨-x, (Int.cast_neg _).symm⟩

private theorem above_one (ho : Odd k) (hz : z ∈ AddSubgroup.closure (roots k))
    (two : z * star z = 2) : 1 < k := by
  have pos := ho.pos
  by_contra! le
  obtain rfl : k = 1 := by omega
  obtain ⟨a, rfl⟩ := integer_sum hz
  rw [star_intCast] at two
  have h : a * a = 2 := by exact_mod_cast two
  have e := Int.mul_emod a a 3
  rw [h] at e
  have lo := Int.emod_nonneg a (by decide : (3 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 3)
  interval_cases a % 3 <;> norm_num at e

private theorem extra_factor (ho : Odd k) (miss : ¬k ∣ 105) :
    ∃ r m : ℕ, r.Prime ∧ k = r * m ∧ (r ∣ m ∨ 7 < r) := by
  let g := k.gcd 105
  obtain ⟨b, prod⟩ : g ∣ k := Nat.gcd_dvd_left _ _
  have ne : b ≠ 1 := fun e => miss (by rw [prod, e, mul_one]; exact Nat.gcd_dvd_right _ _)
  have prime := Nat.minFac_prime ne
  obtain ⟨t, ht⟩ := Nat.minFac_dvd b
  have eq : k = b.minFac * (g * t) :=
    prod.trans ((congrArg (g * ·) ht).trans (mul_left_comm _ _ _))
  refine ⟨b.minFac, g * t, prime, eq, ?_⟩
  have dv : b.minFac ∣ k := ⟨_, eq⟩
  by_cases large : 7 < b.minFac
  · exact .inr large
  have small : ∀ j : Fin 8, j.val.Prime → Odd j.val → j.val ∣ 105 := by decide
  have common := Nat.dvd_gcd dv (small ⟨b.minFac, by omega⟩ prime (ho.of_dvd_nat dv))
  exact .inl (dvd_mul_of_dvd_left common _)

/-- Up to a phase, a sum of squared modulus two in an odd alphabet is supported
over a nontrivial divisor of 105 belonging to the original order. -/
theorem reduce_alphabet (ho : Odd k) (hz : z ∈ AddSubgroup.closure (roots k))
    (two : z * star z = 2) :
    ∃ n : ℕ, 1 < n ∧ n ∣ 105 ∧ n ∣ k ∧ ∃ a ∈ roots k,
      ∃ b ∈ AddSubgroup.closure (roots n), z = a * b ∧ b * star b = 2 := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    by_cases dv : k ∣ 105
    · exact ⟨k, above_one ho hz two, dv, dvd_refl _, 1, one_pow _, z, hz, (one_mul _).symm, two⟩
    obtain ⟨r, m, hr, rfl, use⟩ := extra_factor ho dv
    have ro := ho.of_dvd_nat (Nat.dvd_mul_right r m)
    have md := Nat.dvd_mul_left m r
    have mo := ho.of_dvd_nat md
    have lt : m < r * m := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt mo.pos
    have drop : ∃ a ∈ roots (r * m), ∃ b ∈ AddSubgroup.closure (roots m),
        z = a * b ∧ b * star b = 2 := by
      rcases use with rep | large
      · exact repeated_drop ro mo.pos rep hz two
      exact (prime_step hr ro mo.pos (.inr large.le) hz two).resolve_right
        (fun h => large.ne h.1.symm)
    obtain ⟨a, ha, b, hb, eq, norm⟩ := drop
    obtain ⟨n, hn, small, nd, c, hc, y, hy, form, ny⟩ := ih m lt mo hb norm
    exact ⟨n, hn, small, nd.trans md, a * c, Interval.root_mul ha (letter_of_dvd md hc),
      y, hy, by rw [eq, form, mul_assoc], ny⟩

end ConductorDescent.SmallNorm
