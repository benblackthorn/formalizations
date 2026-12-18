module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Multiplicities in a vanishing sum over a prime power

The cyclotomic polynomial translates the quotient by multiples of the smaller
power. Its translates have disjoint exponent intervals, so each coefficient
of the quotient occurs once in each interval.
-/

public section

namespace ConductorDescent

open Polynomial

private theorem translated_coefficient {p N r j : ℕ} (hr : r < N) (hj : j < p)
    (Q : ℚ[X]) (hq : Q.natDegree < N) :
    ((∑ i ∈ Finset.range p, (X ^ N) ^ i) * Q).coeff (r + N * j) = Q.coeff r := by
  rw [Finset.sum_mul, finsetSum_coeff, Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr hj)]
  · rw [← pow_mul, coeff_X_pow_mul]
  intro i _ hij
  rw [← pow_mul, coeff_X_pow_mul']
  rcases lt_or_gt_of_ne hij with h | h
  · have hi := Nat.mul_le_mul_left N (show i + 1 ≤ j from h)
    rw [Nat.mul_succ] at hi
    rw [ite_eq_left (by omega)]
    apply coeff_eq_zero_of_natDegree_lt
    omega
  · have hi := Nat.mul_le_mul_left N (show j + 1 ≤ i from h)
    rw [Nat.mul_succ] at hi
    rw [ite_eq_right (by omega)]

/-- If the powers sum to zero, each exponent below the smaller prime power
occurs as often as every one of its lifts to the larger power. -/
theorem prime_power_fibre_card {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (e : ι → ℕ) (he : ∀ x, e x < p ^ (n + 1)) (hz : ∑ x, ζ ^ e x = 0)
    {r j : ℕ} (hr : r < p ^ n) (hj : j < p) :
    Fintype.card {x // e x = r + p ^ n * j} = Fintype.card {x // e x = r} := by
  let P : ℚ[X] := ∑ x, X ^ e x
  have hpw : 0 < p ^ (n + 1) := pow_pos hp.pos _
  have hvan : aeval ζ P = 0 := by simp [P, hz]
  have hd : cyclotomic (p ^ (n + 1)) ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat hζ hpw]
    exact minpoly.dvd ℚ ζ hvan
  obtain ⟨Q, hQ⟩ := hd
  have hdeg : Q.natDegree < p ^ n := by
    by_cases h : Q = 0
    · simpa [h] using pow_pos hp.pos n
    have d : P.natDegree ≤ p ^ (n + 1) - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      rw [natDegree_X_pow]
      have := he i
      omega
    rw [hQ, natDegree_mul (cyclotomic_ne_zero _ _) h, natDegree_cyclotomic,
      Nat.totient_prime_pow_succ hp, Nat.mul_sub_one, pow_succ] at d
    have hlt := Nat.mul_le_mul_left (p ^ n) hp.one_le
    have hpos : 0 < p ^ n := pow_pos hp.pos _
    omega
  have hcoeff (d : ℕ) : P.coeff d = (Fintype.card {x // e x = d} : ℚ) := by
    simp only [P, finsetSum_coeff, coeff_X_pow, eq_comm (a := d), Finset.sum_boole,
      Fintype.card_subtype]
  suffices P.coeff (r + p ^ n * j) = P.coeff r by
    rw [hcoeff, hcoeff] at this
    exact_mod_cast this
  rw [hQ, cyclotomic_prime_pow_eq_geom_sum hp, translated_coefficient hr hj Q hdeg]
  simpa using (translated_coefficient hr hp.pos Q hdeg).symm

end ConductorDescent
