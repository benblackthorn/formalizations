module

public import BHP6MarkedTraceInput
public import Mathlib.Algebra.Polynomial.Roots
public section

namespace BHP6.MarkedTraceInput

open Matrix Polynomial

/-- Canonical quadratic presentation of the exact ascending integer vector.
The zero default is unreachable for the selected chart's three-term vector. -/
@[expose] noncomputable def polyOfThree (v : List ℤ) : ℚ[X] :=
  monomial 0 (v.getD 0 0 : ℚ) + monomial 1 (v.getD 1 0 : ℚ) +
    monomial 2 (v.getD 2 0 : ℚ)

/-- Selected order-21 polynomial submatrix of the cleared real circle pencil. -/
@[expose] noncomputable def markedPolynomial (m : Mark) : Matrix (Fin 21) (Fin 21) ℚ[X] :=
  Matrix.of fun i j => polyOfThree (BHP6.Dita.RawChart.chartCoefficients (rmap m i) (cmap m j))

end BHP6.MarkedTraceInput
