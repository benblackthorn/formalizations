module

public import BHP6PackedFirst
public import BHP6PackedSecond
public import BHP6ArchivedGcdIntegerChecker
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

namespace BHP6.SignedBase

open Matrix Polynomial
open scoped Polynomial
open BHP6.MarkedTraceInput

theorem archive_digit (m : Mark) (n : ℕ) :
    (archivedPolynomial m).coeff n = ((archivedCoefficients m).getD n 0 : ℚ) := by
  rw [← cast_archive]
  change ((ofCoeffList (archivedCoefficients m)).map (Int.castRingHom ℚ)).coeff n = _
  simp [Polynomial.coeff_map, Polynomial.coeff_ofCoeffList]

private theorem degree_first : (archivedPolynomial .first).natDegree = 41 := by
  have nz : (archivedPolynomial .first).coeff 41 ≠ 0 := by rw [archive_digit]; decide
  have low := Polynomial.le_natDegree_of_ne_zero nz
  have high := archived_degree_bound .first
  have lt : (archivedPolynomial .first).natDegree ≠ 42 := by
    intro e
    have lead : (archivedPolynomial .first).leadingCoeff = 0 := by
      rw [← Polynomial.coeff_natDegree, e, archive_digit]
      decide
    exact nz (by rw [Polynomial.leadingCoeff_eq_zero.mp lead, Polynomial.coeff_zero])
  omega

private theorem degree_second : (archivedPolynomial .second).natDegree = 42 := by
  have nz : (archivedPolynomial .second).coeff 42 ≠ 0 := by rw [archive_digit]; decide
  exact le_antisymm (archived_degree_bound .second) (Polynomial.le_natDegree_of_ne_zero nz)

/-- Both exact labelled polynomials, both degrees, and their monic gcd.
This is not a reconstruction of any prior execution or receipt. -/
theorem packed_determinants :
    (markedPolynomial .first).det = archivedPolynomial .first ∧
    (markedPolynomial .second).det = archivedPolynomial .second ∧
    (markedPolynomial .first).det.natDegree = 41 ∧
    (markedPolynomial .second).det.natDegree = 42 ∧
    gcd (markedPolynomial .first).det (markedPolynomial .second).det = (X^2+1)^13 := by
  rw [packed_first, packed_second]
  exact ⟨rfl, rfl, degree_first, degree_second, BHP6.ArchivedGcd.archived_gcd⟩

end BHP6.SignedBase
