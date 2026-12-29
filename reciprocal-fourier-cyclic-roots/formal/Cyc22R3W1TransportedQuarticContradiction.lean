module

public import Cyc22R3W1QuarticSquareFromReducedSigns
public import Cyc22R3W1QuarticChartObstruction

public section

/-! Contradiction receiver for two already supplied readbacks of the same transported literal
root polynomial. The polynomial is the monic-degree-eight affine transport of the exact
witness's original three-hole complement. No affine classification or square transport is
carried out by this leaf. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Polynomial

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Degree-eight root polynomial transported by affine substitution with leading scale restored. -/
@[expose] def C22R3W1QuarticSquareWitness.affineTransportedRootPolynomial
    {C D : Finset (ZMod 11)} (J : C22R3W1QuarticSquareWitness C D) (u v : ZMod 11) :
    Polynomial (ZMod 11) :=
  Polynomial.C (u ^ 8) *
    (c22R3W1NonoverlapRootPolynomial J.overlap J.absentMinus J.absentPlus).comp
      (Polynomial.C u⁻¹ * (X - Polynomial.C v))

/-- Both readbacks use the same affine map and original hole polynomial.
The nonzero scale is explicit even though its role is upstream in
proving the two equalities. No interpretation of the old sign labels
or choice of the key sent to zero is needed in this receiver. -/
theorem C22R3W1QuarticSquareWitness.false_of_affineTransported_readbacks
    {C D : Finset (ZMod 11)} (J : C22R3W1QuarticSquareWitness C D) (u v : ZMod 11)
    (hChart : J.affineTransportedRootPolynomial u v = c22R3W1NonoverlapRootPolynomial 0 (-1) 1 ∨
      J.affineTransportedRootPolynomial u v = c22R3W1NonoverlapRootPolynomial 0 1 3)
    (hSquare : ∃ a b c d : ZMod 11, J.affineTransportedRootPolynomial u v =
      (c22R3W1MonicQuartic a b c d) ^ 2 - Polynomial.C (u ^ 8 * J.k)) : False := by
  obtain ⟨a, b, c, d, h⟩ := hSquare
  exact (c22R3W1_not_quartic_square_of_supplied_chart _ hChart a b c d (u ^ 8 * J.k)) h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
