module

public import Cyc22ActualMatchedCyclotomic11Field
public import Cyc22ActualCRTExactSupportDescent

public section

/-! Concrete rational cyclotomic coefficients for the actual C22 relation, preserving the two
input and two output channel zero patterns at the original CRT sites. The field is the named
rational AdjoinRoot and its local target algebra sends ξ to the very same q^12. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field

/-- One pair of concrete base-field words preserves all four zero
patterns of the same original, actual C22 relation. -/
theorem c22Actual_relation_crtExactFourZeroPatterns_over_matchedCyclotomic11
    (q : C22ProjectiveRoot) (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0) :
    ∃ a b : ZMod 11 → C22MatchedCyclotomic11, ∀ r : ZMod 11,
      (a r = 0 ↔ d (Sum.inr (c22ActualSiteAtCRT 0 r)) = 0) ∧
      (b r = 0 ↔ d (Sum.inr (c22ActualSiteAtCRT 1 r)) = 0) ∧
      (fourierEval c22MatchedCyclotomic11Generator (fun x => a x + b x) r = 0 ↔
        d (Sum.inl (c22ActualSiteAtCRT 0 r)) = 0) ∧
      (fourierEval c22MatchedCyclotomic11Generator (fun x => a x - b x) r = 0 ↔
        d (Sum.inl (c22ActualSiteAtCRT 1 r)) = 0) := by
  let : Infinite C22MatchedCyclotomic11 := c22MatchedCyclotomic11_infinite
  let : Algebra C22MatchedCyclotomic11 ℂ := c22MatchedCyclotomic11ComplexAlgebra q
  have hξ : algebraMap C22MatchedCyclotomic11 ℂ c22MatchedCyclotomic11Generator =
      c22ActualCRTPrimeRoot q := c22MatchedCyclotomic11_algebraMap_generator q
  exact (c22Actual_relation_crtExactFourZeroPatterns_descend
    q c22MatchedCyclotomic11Generator hξ d hRel).2

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
