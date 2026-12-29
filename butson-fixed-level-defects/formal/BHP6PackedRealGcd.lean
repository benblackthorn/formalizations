module

public import BHP6PackedDeterminants
public import Mathlib.Algebra.Polynomial.FieldDivision

public section

namespace BHP6.SignedBase

open Polynomial
open scoped Polynomial
open BHP6.MarkedTraceInput

/-- The ordinary Euclidean gcd need not be the *normalized* monic gcd.
A root of both inputs kills the former by Bézout, then the latter by
divisibility in this direction. No equality of gcd conventions is used. -/
theorem normalized_root (p q : ℚ[X]) (t : ℝ)
    (hp : p.eval₂ (Rat.castHom ℝ) t = 0)
    (hq : q.eval₂ (Rat.castHom ℝ) t = 0) :
    (gcd p q).eval₂ (Rat.castHom ℝ) t = 0 := by
  have d : EuclideanDomain.gcd p q ∣ gcd p q :=
    dvd_gcd (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q)
  obtain ⟨r, hr⟩ := d
  rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_gcd_eq_zero hp hq, zero_mul]

/-- The two polynomial determinants cannot vanish at the same real t. -/
theorem packed_no_common_real_zero (t : ℝ) :
    ¬ ((markedPolynomial .first).det.eval₂ (Rat.castHom ℝ) t = 0 ∧
       (markedPolynomial .second).det.eval₂ (Rat.castHom ℝ) t = 0) := by
  rintro ⟨h₁, h₂⟩
  have hz := normalized_root _ _ t h₁ h₂
  rw [packed_determinants.2.2.2.2, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at hz
  have h : 0 < t ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg t) zero_lt_one
  exact (ne_of_gt (pow_pos h 13)) hz

end BHP6.SignedBase
