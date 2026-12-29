module

public import Cyc22ActualJointNormalizedReducedDichotomy
public import RFProtected_Legendre_Kary_Signed_PrimeFourierSupportBound

public section

/-! Prime uncertainty on the original three-site time slice in the normalized same-q C22 frame.
The positive prime root is q^12. The field-to-complex embedding preserves both literal support
sets of the selected row. The output sets C,D retain their original CRT keys, with no affine
normalization or reflection. The two input parities are kept distinct: twice the transform of
side 0 is the sum of the channel transforms, while side 1 is their difference. Thus a three-site
input on either literal parity gives w≤1 when the two output masks each have size five. No
reduced capacity, reverse residue nonvanishing, or moment premise. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace C22MatchedJointNormalizedCRT

/-- The complex readback of the same positive transform, pointwise on
the unchanged prime keys. -/
theorem matchedEmbedding_fourierEval (q : C22ProjectiveRoot)
    (w : ZMod 11 → C22MatchedCyclotomic11) (r : ZMod 11) :
    c22MatchedCyclotomic11Embedding q
      (fourierEval c22MatchedCyclotomic11Generator w r) =
    fourierEval (c22ActualCRTPrimeRoot q) (fun x => c22MatchedCyclotomic11Embedding q (w x)) r := by
  simp only [fourierEval,map_sum,map_mul,map_pow,c22MatchedCyclotomic11Embedding_generator]

theorem matchedEmbedding_primeSupports (q : C22ProjectiveRoot)
    (w : ZMod 11 → C22MatchedCyclotomic11) :
    supportSites (fun x => c22MatchedCyclotomic11Embedding q (w x)) = coefficientSupport w ∧
    supportSites (fourierEval (c22ActualCRTPrimeRoot q)
        (fun x => c22MatchedCyclotomic11Embedding q (w x))) =
      coefficientSupport (fourierEval c22MatchedCyclotomic11Generator w) := by
  constructor
  · ext r
    simp only [supportSites,Finset.mem_filter,Finset.mem_univ,true_and,mem_coefficientSupport]
    exact not_congr (map_eq_zero_iff _ (c22MatchedCyclotomic11Embedding_injective q))
  · ext r
    simp only [supportSites,Finset.mem_filter,Finset.mem_univ,true_and,mem_coefficientSupport]
    rw [← matchedEmbedding_fourierEval q w r]
    exact not_congr (map_eq_zero_iff _ (c22MatchedCyclotomic11Embedding_injective q))

/-- Apply prime uncertainty over ℂ and transport the two support
cardinalities back to the actual matched coefficient field. -/
theorem matchedPrimeFourier_support_floor (q : C22ProjectiveRoot)
    (w : ZMod 11 → C22MatchedCyclotomic11) (hLive : (coefficientSupport w).Nonempty) :
    12 ≤ (coefficientSupport w).card +
      (coefficientSupport (fourierEval c22MatchedCyclotomic11Generator w)).card := by
  obtain ⟨r,hr⟩ := hLive
  let z : ZMod 11 → ℂ := fun x => c22MatchedCyclotomic11Embedding q (w x)
  have hw : w r ≠ 0 := (mem_coefficientSupport w r).mp hr
  have hz : ∃ r : ZMod 11, z r ≠ 0 := by
    refine ⟨r,?_⟩
    exact fun h => hw ((map_eq_zero_iff _ (c22MatchedCyclotomic11Embedding_injective q)).mp h)
  have hf := prime_fourier_support_bound (c22ActualCRTPrimeRoot_isPrimitiveRoot q) z hz
  have hSupports := matchedEmbedding_primeSupports q w
  change 12 ≤ (supportSites (fun x => c22MatchedCyclotomic11Embedding q (w x))).card +
    (supportSites (fourierEval (c22ActualCRTPrimeRoot q)
      (fun x => c22MatchedCyclotomic11Embedding q (w x)))).card at hf
  rw [hSupports.1,hSupports.2] at hf
  exact hf

variable {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
  (W : C22MatchedJointNormalizedCRT q a b)

end C22MatchedJointNormalizedCRT

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
