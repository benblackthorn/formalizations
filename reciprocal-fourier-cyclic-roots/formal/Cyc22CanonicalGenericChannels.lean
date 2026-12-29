module

public import Cyc22ActualPositiveTransformCRT
public import RFProtected_Legendre_Kary_Signed_PrimeFourierSupportBound

/-! The actual order-22 transform is owned by ActualPositiveTransformCore.
The prime-11 complex evaluator and the arbitrary-field evaluator used in descent
have the same positive ordered exponents over the complex field. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

/-- Identify the chosen prime root from the physical entry (1,12).
At these labels the parity product is 0 and both residues are 1. -/
theorem c22Actual_prime_root_at_12 (q : C22ProjectiveRoot) :
    c22ActualCRTPrimeRoot q = q.val ^ (12 : ℕ) := by
  have h := c22ActualPositiveEntry_crt q 1 12
  change q.val ^ (12 : ℕ) = (-1 : ℂ) ^ (0 : ℕ) * c22ActualCRTPrimeRoot q ^ (1 : ℕ) at h
  simpa only [pow_zero,one_mul,pow_one] using h.symm

/-- No change of root, row, column, sign or Fourier normalization. -/
theorem c22ActualPositiveTransform_generic_channels (q : C22ProjectiveRoot) (w : Fin 22 → ℂ)
    (r : ZMod 11) :
    c22ActualPositiveTransform q w (c22ActualSiteAtCRT 0 r) =
      fourierEval (c22ActualCRTPrimeRoot q)
        (fun x => c22ActualCRTParityWord w 0 x + c22ActualCRTParityWord w 1 x) r ∧
    c22ActualPositiveTransform q w (c22ActualSiteAtCRT 1 r) =
      fourierEval (c22ActualCRTPrimeRoot q)
        (fun x => c22ActualCRTParityWord w 0 x - c22ActualCRTParityWord w 1 x) r := by
  exact c22ActualPositiveTransform_crt_channels q w r

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
