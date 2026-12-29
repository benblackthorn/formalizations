module

public import Cyc22FiniteExactSupportDescent
public import Cyc22ActualCRTChannelSupport
public import Mathlib.Algebra.BigOperators.Fin

public section

/-! Apply exact finite-row descent to the actual positive C22 CRT channels over a supplied
algebra K → ℂ with ξ sent to the actual q^12. A single row family has an identity row and a
positive transform row for each literal CRT site. Its one descended word preserves the zero
patterns of both input parity slices and both transformed output channels. The final relation
readback uses original Fourier labels for the input and original coordinate labels for the
output. No chosen cyclotomic field, ramification, rigidity or replay. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

/-- Site index expressed by parity and residue modulo eleven. -/
abbrev C22CRTWordIndex := Fin 2 × ZMod 11
/-- Disjoint coordinate and Fourier copies of the CRT site index. -/
abbrev C22CRTMeasurementIndex := Sum C22CRTWordIndex C22CRTWordIndex

/-- Left rows are identity; right rows evaluate the literal positive CRT
entry at output (t,r) and input (s,x). Both output parities are present. -/
def c22CRTBaseMeasurement {K : Type*} [Field K] (ξ : K) :
    C22CRTMeasurementIndex → C22CRTWordIndex → K
  | .inl p, c => if c = p then 1 else 0
  | .inr (t, r), (s, x) => (-1 : K) ^ (s.val * t.val) * ξ ^ (r.val * x.val)

private theorem c22_crt_measurement_identity {K : Type*} [Field K]
    (ξ : K) (y : C22CRTWordIndex → K) (p : C22CRTWordIndex) :
    (∑ c : C22CRTWordIndex, c22CRTBaseMeasurement ξ (.inl p) c * y c) = y p := by
  change (∑ c : C22CRTWordIndex, (if c = p then (1 : K) else 0) * y c) = y p
  calc
    _ = (if p = p then (1 : K) else 0) * y p := by
      refine Finset.sum_eq_single p ?_ ?_
      · intro c _ hc
        rw [ite_eq_right hc, zero_mul]
      · intro h
        exact (h (Finset.mem_univ p)).elim
    _ = _ := by rw [ite_eq_left rfl, one_mul]

private theorem c22_crt_measurement_channel {K : Type*} [Field K]
    (ξ : K) (y : C22CRTWordIndex → K) (t : Fin 2) (r : ZMod 11) :
    (∑ c : C22CRTWordIndex, c22CRTBaseMeasurement ξ (.inr (t, r)) c * y c) =
      fourierEval ξ (fun x => y (0, x) + (-1 : K) ^ t.val * y (1, x)) r := by
  have hZero : (0 : Fin 2).val = 0 := rfl
  have hOne : (1 : Fin 2).val = 1 := rfl
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [c22CRTBaseMeasurement, hZero, hOne, mul_zero, mul_one, pow_zero, one_mul,
    fourierEval, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm, mul_comm]

private theorem c22_crt_measurement_even {K : Type*} [Field K]
    (ξ : K) (y : C22CRTWordIndex → K) (r : ZMod 11) :
    (∑ c : C22CRTWordIndex, c22CRTBaseMeasurement ξ (.inr (0, r)) c * y c) =
      fourierEval ξ (fun x => y (0, x) + y (1, x)) r := by
  simpa only [show (0 : Fin 2).val = 0 from rfl, pow_zero, one_mul] using
    c22_crt_measurement_channel ξ y 0 r

private theorem c22_crt_measurement_odd {K : Type*} [Field K]
    (ξ : K) (y : C22CRTWordIndex → K) (r : ZMod 11) :
    (∑ c : C22CRTWordIndex, c22CRTBaseMeasurement ξ (.inr (1, r)) c * y c) =
      fourierEval ξ (fun x => y (0, x) - y (1, x)) r := by
  simpa only [show (1 : Fin 2).val = 1 from rfl, pow_one, neg_one_mul, sub_eq_add_neg] using
    c22_crt_measurement_channel ξ y 1 r

private theorem c22_crt_measurement_map {K : Type*} [Field K] [Algebra K ℂ]
    (q : C22ProjectiveRoot) (ξ : K) (hξ : algebraMap K ℂ ξ = c22ActualCRTPrimeRoot q)
    (m : C22CRTMeasurementIndex) (c : C22CRTWordIndex) :
    algebraMap K ℂ (c22CRTBaseMeasurement ξ m c) =
      c22CRTBaseMeasurement (c22ActualCRTPrimeRoot q) m c := by
  cases m with
  | inl p =>
    by_cases h : c = p
    · simp only [c22CRTBaseMeasurement, ite_eq_left h, map_one]
    · simp only [c22CRTBaseMeasurement, ite_eq_right h, map_zero]
  | inr p =>
    rcases p with ⟨t, r⟩
    rcases c with ⟨s, x⟩
    simp only [c22CRTBaseMeasurement, map_mul, map_pow, map_neg, map_one, hξ]

/-- One pair of K-valued words preserves all four exact channel zero
patterns of an actual positive transform. ξ is primitive at order 11
because it maps injectively to the already matched q^12. -/
theorem c22Actual_crtExactFourZeroPatterns_descend
    {K : Type*} [Field K] [Infinite K] [Algebra K ℂ]
    (q : C22ProjectiveRoot) (ξ : K) (hξ : algebraMap K ℂ ξ = c22ActualCRTPrimeRoot q)
    (w : Fin 22 → ℂ) :
    IsPrimitiveRoot ξ 11 ∧ ∃ a b : ZMod 11 → K, ∀ r : ZMod 11,
      (a r = 0 ↔ w (c22ActualSiteAtCRT 0 r) = 0) ∧
      (b r = 0 ↔ w (c22ActualSiteAtCRT 1 r) = 0) ∧
      (fourierEval ξ (fun x => a x + b x) r = 0 ↔
        c22ActualPositiveTransform q w (c22ActualSiteAtCRT 0 r) = 0) ∧
      (fourierEval ξ (fun x => a x - b x) r = 0 ↔
        c22ActualPositiveTransform q w (c22ActualSiteAtCRT 1 r) = 0) := by
  have hPrimImage : IsPrimitiveRoot (algebraMap K ℂ ξ) 11 := by
    rw [hξ]
    exact c22ActualCRTPrimeRoot_isPrimitiveRoot q
  have hPrim : IsPrimitiveRoot ξ 11 :=
    hPrimImage.of_map_of_injective (algebraMap K ℂ).injective
  let x (p : C22CRTWordIndex) : ℂ := w (c22ActualSiteAtCRT p.1 p.2)
  obtain ⟨y, hy⟩ := c22FiniteLinearRows_exactZeroPattern_descends (c22CRTBaseMeasurement ξ) x
  have hRow (m : C22CRTMeasurementIndex) :
      (∑ c : C22CRTWordIndex, c22CRTBaseMeasurement ξ m c * y c) = 0 ↔
      (∑ c : C22CRTWordIndex, c22CRTBaseMeasurement (c22ActualCRTPrimeRoot q) m c * x c) = 0 := by
    simpa only [c22_crt_measurement_map q ξ hξ] using hy m
  refine ⟨hPrim, (fun r => y (0, r)), (fun r => y (1, r)), ?_⟩
  intro r
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [c22_crt_measurement_identity, x] using hRow (.inl (0, r))
  · simpa only [c22_crt_measurement_identity, x] using hRow (.inl (1, r))
  · have hEven : c22ActualPositiveTransform q w (c22ActualSiteAtCRT 0 r) =
        fourierEval (c22ActualCRTPrimeRoot q) (fun z => x (0, z) + x (1, z)) r :=
      (c22ActualPositiveTransform_generic_channels q w r).1
    simpa only [c22_crt_measurement_even, ← hEven] using hRow (.inr (0, r))
  · have hOdd : c22ActualPositiveTransform q w (c22ActualSiteAtCRT 1 r) =
        fourierEval (c22ActualCRTPrimeRoot q) (fun z => x (0, z) - x (1, z)) r :=
      (c22ActualPositiveTransform_generic_channels q w r).2
    simpa only [c22_crt_measurement_odd, ← hOdd] using hRow (.inr (1, r))

/-- In the actual labelled relation, the four comparisons are with the
same original tags at each CRT site, not only with their totals. -/
theorem c22Actual_relation_crtExactFourZeroPatterns_descend
    {K : Type*} [Field K] [Infinite K] [Algebra K ℂ]
    (q : C22ProjectiveRoot) (ξ : K) (hξ : algebraMap K ℂ ξ = c22ActualCRTPrimeRoot q)
    (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0) :
    IsPrimitiveRoot ξ 11 ∧ ∃ a b : ZMod 11 → K, ∀ r : ZMod 11,
      (a r = 0 ↔ d (Sum.inr (c22ActualSiteAtCRT 0 r)) = 0) ∧
      (b r = 0 ↔ d (Sum.inr (c22ActualSiteAtCRT 1 r)) = 0) ∧
      (fourierEval ξ (fun x => a x + b x) r = 0 ↔ d (Sum.inl (c22ActualSiteAtCRT 0 r)) = 0) ∧
      (fourierEval ξ (fun x => a x - b x) r = 0 ↔ d (Sum.inl (c22ActualSiteAtCRT 1 r)) = 0) := by
  obtain ⟨hPrim, a, b, hPatterns⟩ :=
    c22Actual_crtExactFourZeroPatterns_descend q ξ hξ (c22ActualRelationFourierWord d)
  refine ⟨hPrim, a, b, ?_⟩
  intro r
  simpa only [c22ActualRelationFourierWord,
    c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel, neg_eq_zero]
    using hPatterns r

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
