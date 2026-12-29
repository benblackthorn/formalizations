module

public import Cyc22ActualMatchedCyclotomic11Residue
public import Mathlib.Algebra.Ring.GeomSum

public section

/-! The literal prime residue of an integral signed word and of one binomial moment. Signs
belong to the coefficients and remain signs under reduction. Integer-root character powers
reduce to one. For the geometric factor use ξ−1: its residue is the natural exponent cast to
ZMod 11. This uses a finite sum in the ring of integers, not division inside a residue ring or
division by the opposite generator. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Geometric sum of powers of the integral cyclotomic generator. -/
def c22MatchedCyclotomic11GeomFactor (q : C22ProjectiveRoot) (n : ℕ) :
    C22MatchedCyclotomic11Integers :=
  ∑ j ∈ Finset.range n, (c22MatchedCyclotomic11IntegralGenerator q) ^ j

theorem c22MatchedCyclotomic11_rootSubOne_mul_geomFactor (q : C22ProjectiveRoot) (n : ℕ) :
    (c22MatchedCyclotomic11IntegralGenerator q - 1) * c22MatchedCyclotomic11GeomFactor q n =
      (c22MatchedCyclotomic11IntegralGenerator q) ^ n - 1 :=
  mul_geom_sum (c22MatchedCyclotomic11IntegralGenerator q) n

theorem c22MatchedCyclotomic11Residue_geomFactor (q : C22ProjectiveRoot) (n : ℕ) :
    c22MatchedCyclotomic11ResidueMap q (c22MatchedCyclotomic11GeomFactor q n) = (n : ZMod 11) := by
  simp only [c22MatchedCyclotomic11GeomFactor, map_sum, map_pow,
    c22MatchedCyclotomic11ResidueMap_generator, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_one]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
