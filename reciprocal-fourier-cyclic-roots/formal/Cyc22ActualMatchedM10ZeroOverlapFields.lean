module

public import Cyc22ActualMatchedM10RigidFields
public import Cyc22R3OrientedZeroOverlapOfNormalizedSpectra

public section

/-! The w=0 field of the actual chosen M10 case record, in both literal orientations. For the
original positive orientation, its independently normalized reverse pair represents
2·reverse.scale times the two original positive spectra. Positive Fourier reflection is used
only to read the individual degree budgets. For the inverse-root orientation, the original
forward pair represents forward.scale/11 times the two inverse spectra, pointwise at the same
key by exact inverse composition. It is not a reflected-site identification. This closes only
overlap zero. No Paley, overlap one, rank/census, or build claim. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)
open C22MatchedJointNormalizedCRT (coefficientSupport mem_coefficientSupport)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

private abbrev xi := c22MatchedCyclotomic11Generator

private def c22_r3_calibrate_positive_spectrum
    (q : C22ProjectiveRoot) (a b : ZMod 11 → C22MatchedCyclotomic11)
    (V : C22MatchedJointNormalizedCRT q (c22M10MatchedForwardPlus a b)
      (c22M10MatchedForwardMinus a b)) :
    C22R3IndependentSpectralPair q (fourierEval xi a) (fourierEval xi b) where
  scale := 2*V.scale
  scale_ne_zero := mul_ne_zero (by norm_num) V.scale_ne_zero
  largeInt := V.plusInt
  smallInt := V.minusInt
  large_map x := by
    change V.plusK x = (2*V.scale)*fourierEval xi a x
    rw [V.plus_scaled]
    change V.scale * (fourierEval xi (fun x => a x + b x) x +
      fourierEval xi (fun x => a x - b x) x) = _
    rw [c22_fourierEval_add,c22_fourierEval_sub]
    ring
  small_map x := by
    change V.minusK x = (2*V.scale)*fourierEval xi b x
    rw [V.minus_scaled]
    change V.scale * (fourierEval xi (fun x => a x + b x) x -
      fourierEval xi (fun x => a x - b x) x) = _
    rw [c22_fourierEval_add,c22_fourierEval_sub]
    ring

private theorem c22_r3_positive_scaled_spectrum_support {K : Type*} [Field K] [CharZero K]
    (eta : K) (hEta : IsPrimitiveRoot eta 11) (z w : ZMod 11 → K) (c : K) (hc : c ≠ 0)
    (hWord : ∀ x, z x = c*fourierEval eta w x) :
    coefficientSupport (fourierEval eta z) = c22ReflectResidueMask (supportSites w) := by
  have hWordEq : z = fun x => c*fourierEval eta w x := funext hWord
  have hPoint (x : ZMod 11) : fourierEval eta z x = (c*11)*w (-x) := by
    rw [hWordEq,c22_fourierEval_scale,c22_fourierEval_positive_twice eta hEta]
    rw [mul_assoc]
  have hc11 : c*(11 : K) ≠ 0 := mul_ne_zero hc (by norm_num)
  classical
  ext x
  simp only [mem_coefficientSupport,c22_mem_reflectResidueMask,supportSites,Finset.mem_filter,
    Finset.mem_univ,true_and,hPoint x,ne_eq,mul_eq_zero,hc11,false_or]

/-- The original positive root, with its actual rebased and independently
chosen reverse pair. Both degree capacities are read separately. -/
theorem c22ActualMatchedM10_forward_wzero_excluded
    (q : C22ProjectiveRoot) (a b : ZMod 11 → C22MatchedCyclotomic11)
    (F : C22MatchedM10RigidityFrame q a b)
    (hScope : C22M10ThreeMomentScope (c22M10MatchedForwardStats a b)
      (C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced)
      (C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced))
    (hOverlap : c22M10OutputOverlap c22MatchedCyclotomic11Generator a b = 0) : False := by
  let V := F.reverse
  let N := c22_r3_calibrate_positive_spectrum q a b V
  have hxi := c22MatchedCyclotomic11Generator_isPrimitiveRoot q
  have hA : V.plusFrequencySupport.card = (supportSites a).card := by
    have h := c22_r3_positive_scaled_spectrum_support xi hxi V.plusK a N.scale N.scale_ne_zero
      (fun x => N.large_map x)
    change (coefficientSupport (fourierEval xi V.plusK)).card = (supportSites a).card
    rw [h,c22_card_reflectResidueMask]
  have hB : V.minusFrequencySupport.card = (supportSites b).card := by
    have h := c22_r3_positive_scaled_spectrum_support xi hxi V.minusK b N.scale N.scale_ne_zero
      (fun x => N.small_map x)
    change (coefficientSupport (fourierEval xi V.minusK)).card = (supportSites b).card
    rw [h,c22_card_reflectResidueMask]
  have hLarge : C22InReducedPolynomialSpace ((supportSites a).card-1) N.largeReduced := by
    change C22InReducedPolynomialSpace ((supportSites a).card-1) V.plusReduced
    simpa only [hA] using V.reducedPolynomialCapacity.1
  have hSmall : C22InReducedPolynomialSpace ((supportSites b).card-1) N.smallReduced := by
    change C22InReducedPolynomialSpace ((supportSites b).card-1) V.minusReduced
    simpa only [hB] using V.reducedPolynomialCapacity.2
  exact c22_r3_oriented_zero_overlap_of_normalized_spectra
      q xi hxi a b N hLarge hSmall _ hScope hOverlap

private def c22_r3_calibrate_inverse_spectrum
    (q : C22ProjectiveRoot) (a b : ZMod 11 → C22MatchedCyclotomic11)
    (W : C22MatchedJointNormalizedCRT q a b) :
    C22R3IndependentSpectralPair q
      (fourierEval (xi⁻¹) (c22M10MatchedForwardPlus a b))
      (fourierEval (xi⁻¹) (c22M10MatchedForwardMinus a b)) where
  scale := W.scale/11
  scale_ne_zero := div_ne_zero W.scale_ne_zero (by norm_num)
  largeInt := W.plusInt
  smallInt := W.minusInt
  large_map x := by
    change W.plusK x = (W.scale/11)*fourierEval (xi⁻¹) (fourierEval xi (fun y => a y+b y)) x
    rw [W.plus_scaled,c22PrimeEleven_fourierEval_inverse_comp_apply
      (c22MatchedCyclotomic11Generator_isPrimitiveRoot q)]
    rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (11 : C22MatchedCyclotomic11) ≠ 0)]
  small_map x := by
    change W.minusK x = (W.scale/11)*fourierEval (xi⁻¹) (fourierEval xi (fun y => a y-b y)) x
    rw [W.minus_scaled,c22PrimeEleven_fourierEval_inverse_comp_apply
      (c22MatchedCyclotomic11Generator_isPrimitiveRoot q)]
    rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (11 : C22MatchedCyclotomic11) ≠ 0)]

/-- The inverse orientation is at ξ⁻¹ on literal original keys, with
the original forward normalization correctly calibrated to that
orientation's two spectra. -/
theorem c22ActualMatchedM10_reverse_wzero_excluded
    (q : C22ProjectiveRoot) (a b : ZMod 11 → C22MatchedCyclotomic11)
    (F : C22MatchedM10RigidityFrame q a b)
        (hInv : IsPrimitiveRoot (c22MatchedCyclotomic11Generator⁻¹) 11)
    (hScope : C22M10ThreeMomentScope (c22M10MatchedReverseStats a b)
      (C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced)
      (C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced))
    (hOverlap : c22M10OutputOverlap (c22MatchedCyclotomic11Generator⁻¹)
      (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b) = 0) : False := by
  let A := c22M10MatchedForwardPlus a b
  let B := c22M10MatchedForwardMinus a b
  let W := F.forward
  let N := c22_r3_calibrate_inverse_spectrum q a b W
  obtain ⟨_,_,_,_,hPlus,hMinus⟩ := W.exact_field_zero_patterns
  have hA : W.plusFrequencySupport = supportSites A := by
    classical
    ext x
    simpa only [mem_coefficientSupport,supportSites,Finset.mem_filter,Finset.mem_univ,true_and]
      using not_congr (hPlus x)
  have hB : W.minusFrequencySupport = supportSites B := by
    classical
    ext x
    simpa only [mem_coefficientSupport,supportSites,Finset.mem_filter,Finset.mem_univ,true_and]
      using not_congr (hMinus x)
  have hLarge : C22InReducedPolynomialSpace ((supportSites A).card-1) N.largeReduced := by
    change C22InReducedPolynomialSpace ((supportSites A).card-1) W.plusReduced
    simpa only [hA] using W.reducedPolynomialCapacity.1
  have hSmall : C22InReducedPolynomialSpace ((supportSites B).card-1) N.smallReduced := by
    change C22InReducedPolynomialSpace ((supportSites B).card-1) W.minusReduced
    simpa only [hB] using W.reducedPolynomialCapacity.2
  exact c22_r3_oriented_zero_overlap_of_normalized_spectra q (xi⁻¹) hInv A B N
    hLarge hSmall _ hScope hOverlap

/-- The two w=0 fields on exactly the frame chosen by the actual case
package. Other exceptional fields remain separate. -/
theorem c22ActualMatchedM10_wzero_fields (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11)
    (hLive : C22M10TwoChannelLive c22MatchedCyclotomic11Generator a b) :
    let F := c22MatchedM10RigidityFrame q a b hLive
    let R := C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced
    let I := C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced
    (C22M10ThreeMomentScope (c22M10MatchedForwardStats a b) R I →
      c22M10OutputOverlap c22MatchedCyclotomic11Generator a b = 0 → False) ∧
    (IsPrimitiveRoot (c22MatchedCyclotomic11Generator⁻¹) 11 →
      C22M10ThreeMomentScope (c22M10MatchedReverseStats a b) I R →
      c22M10OutputOverlap (c22MatchedCyclotomic11Generator⁻¹)
        (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b) = 0 → False) :=
  ⟨c22ActualMatchedM10_forward_wzero_excluded q a b (c22MatchedM10RigidityFrame q a b hLive),
   c22ActualMatchedM10_reverse_wzero_excluded q a b (c22MatchedM10RigidityFrame q a b hLive)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
