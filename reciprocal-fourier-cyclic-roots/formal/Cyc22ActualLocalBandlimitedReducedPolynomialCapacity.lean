module

public import Cyc22ActualBandlimitedReducedPolynomialCapacity
public import Cyc22RankTwentyCommonLocalScalar
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

public section

/-! Degree capacity for an arbitrary word over the actual local ring. If its residue is
primitive, one joint integral normalization of the same field word has a common nonzero scalar.
The primitive comparison represents that scalar by a local unit, so the global degree cap is
pulled back to the original local residue. The support comparison is made in characteristic
zero; a nonzero field scalar is not assumed to have nonzero residue. No rank or parity cap
asserted here. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)
open C22MatchedJointNormalizedCRT (coefficientSupport mem_coefficientSupport)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

theorem c22MatchedLocal_bandlimited_reducedPolynomial (q : C22ProjectiveRoot)
    (w : ZMod 11 → C22MatchedCyclotomic11AtResiduePrime q) :
    C22InReducedPolynomialSpace
      ((coefficientSupport (fourierEval c22MatchedCyclotomic11Generator
        (c22MatchedCyclotomic11LocalToField q ∘ w))).card - 1)
      (c22MatchedCyclotomic11LocalResidueMap q ∘ w) := by
  let φ := c22MatchedCyclotomic11LocalToField q
  let ρ := c22MatchedCyclotomic11LocalResidueMap q
  by_cases hPrim : ∃ i, ρ (w i) ≠ 0
  · obtain ⟨i,hi⟩ := hPrim
    have hφ : Function.Injective φ := c22MatchedCyclotomic11LocalToField_injective q
    have hWi : w i ≠ 0 := fun h => hi (by rw [h,map_zero])
    have hKi : (φ ∘ w) i ≠ 0 := fun h => hWi (hφ (h.trans (map_zero φ).symm))
    obtain ⟨s,hs,z,hS,hZ⟩ := c22MatchedCyclotomic11_jointIntegralNormalization q (φ ∘ w) i hKi
    let zL := c22MatchedCyclotomic11ToLocalRing q ∘ z
    have hL (r : ZMod 11) : φ (zL r) = s * φ (w r) :=
      (c22MatchedCyclotomic11LocalToField_algebraMap q (z r)).trans (hS r)
    have hPrimZ : ∃ r, ρ (zL r) ≠ 0 := by
      obtain ⟨r,hr⟩ := hZ
      exact ⟨r,fun h => hr
          ((c22MatchedCyclotomic11LocalResidueMap_algebraMap q (z r)).symm.trans h)⟩
    obtain ⟨c,_hc,hEq,hUnit⟩ := c22_common_local_scalar_of_primitive_source φ hφ ρ
      (c22MatchedCyclotomic11Local_isUnit_of_residue_ne_zero q) w zL s hL ⟨i,hi⟩
    have hc : ρ c ≠ 0 := hUnit.mpr hPrimZ
    let A := fourierEval c22MatchedCyclotomic11Generator (φ ∘ w)
    let B := fourierEval c22MatchedCyclotomic11Generator
      (fun r => algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 (z r))
    have hFourier (r : ZMod 11) : B r = s * A r := by
      simp only [A,B,fourierEval,hS,mul_assoc,Finset.mul_sum]
    have hSupports : coefficientSupport B = coefficientSupport A := by
      ext r
      simp only [mem_coefficientSupport,hFourier]
      exact ⟨fun h hz => h (by rw [hz,mul_zero]),fun h => mul_ne_zero hs h⟩
    have hGlobal : C22InReducedPolynomialSpace ((coefficientSupport B).card - 1)
        (fun r => c22MatchedCyclotomic11ResidueMap q (z r)) :=
      c22MatchedCyclotomic11_bandlimited_reducedPolynomial q z
    obtain ⟨p,hp,hEval⟩ := hGlobal
    refine ⟨Polynomial.C ((ρ c)⁻¹) * p,?_ ,?_⟩
    · rw [hSupports] at hp
      exact (Polynomial.natDegree_C_mul_le _ _).trans hp
    · intro r
      have hResidue : c22MatchedCyclotomic11ResidueMap q (z r) = ρ c * ρ (w r) := calc
        _ = ρ (zL r) := (c22MatchedCyclotomic11LocalResidueMap_algebraMap q (z r)).symm
        _ = ρ (c * w r) := congrArg ρ (hEq r)
        _ = _ := map_mul ρ _ _
      change (Polynomial.C ((ρ c)⁻¹) * p).eval r = ρ (w r)
      simp only [Polynomial.eval_mul,Polynomial.eval_C,hEval r,hResidue,
          ← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  · refine ⟨0, by simp, ?_⟩
    intro r
    have h : ρ (w r) = 0 := by
      by_contra hn
      exact hPrim ⟨r,hn⟩
    change (0 : Polynomial (ZMod 11)).eval r = ρ (w r)
    rw [Polynomial.eval_zero,h]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
