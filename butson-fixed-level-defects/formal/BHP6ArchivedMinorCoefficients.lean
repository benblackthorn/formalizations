module

public import BHP6MarkedPolynomialUniqueness

public section

namespace BHP6.MarkedTraceInput

open Matrix Polynomial
open scoped BigOperators Polynomial

/-- The two integer vectors in ascending order of degree. The labels
.first and .second specify the minors. These are the stored coefficients,
not an interpolation from the original determinant samples. -/
@[expose] def archivedCoefficients : Mark → List ℤ
  | .first =>
    [-32, -80, -208, -528, 272, -144, 7504, 9744,
     36368, 45472, 94400, 104384, 143936, 132800, 102976, 62784,
     -61568, -91104, -245856, -217568, -288288, -224224, -153504, -125216,
     29536, 0, 124352, 84160, 113984, 102848, 63296, 73280,
     24352, 33456, 6832, 9072, 1424, 1008, 208, -112,
     16, -32]
  | .second =>
    [0, -32, -4, -1168, -48, -15680, 1352, -116112,
     24144, -557504, 167500, -1889600, 663616, -4760064, 1686880, -9225280,
     2866496, -14113216, 3243448, -17416672, 2339168, -17699968, 1109680, -15117024,
     948064, -11032320, 1832376, -6917696, 2453824, -3679232, 2049376, -1606464,
     1109056, -548128, 386636, -136720, 81232, -22592, 8520, -2064,
     208, -64, -4]

/-- The first vector has 42 terms (one exact zero pad at degree 42).
The second has 43. Both finite sums are on the degree addresses 0…42. -/
@[expose] noncomputable def archivedPolynomial (m : Mark) : ℚ[X] :=
  ∑ i : Fin 43, monomial i.val ((archivedCoefficients m).getD i.val 0 : ℚ)

theorem archived_degree_bound (m : Mark) : (archivedPolynomial m).natDegree ≤ 42 := by
  unfold archivedPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

end BHP6.MarkedTraceInput
