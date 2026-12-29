module

public import Order25GapPairLiteralStatement

/-! State the common characteristic polynomial of the selected pair in profile 00001 at all
four embeddings. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

/-- The factored characteristic polynomial for this pair. -/
@[expose] def printedExceptionalPolynomial : Polynomial ℂ :=
  (Polynomial.X-1)^25 * (Polynomial.X^5-1)^56 * (Polynomial.X^10-1)^32

/-- The two original boards of the printed computation, evaluated at the
same primitive embedding each time. This is not a joint-similarity claim. -/
@[expose] def printedExceptionalSpectrumClaim : Prop :=
  ∀ w : Fˣ,
    (angular witness w).charpoly = printedExceptionalPolynomial ∧
    (angular mate w).charpoly = printedExceptionalPolynomial

end LegendrePairs.Order25.FifthCensus.GapData
end
