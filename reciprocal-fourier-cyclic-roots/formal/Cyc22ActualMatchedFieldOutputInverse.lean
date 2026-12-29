module

public import Cyc22ActualLocalInputTaggedRelation
public import Cyc22PrimeElevenFourierInverseComposition

public section

/-! Output coefficients of an exact tagged relation are the negatives of its two actual positive
prime-channel outputs. Applying the inverse at the reciprocal of the same root recovers the
original input at the same literal site, after division by 22 in characteristic zero. No
division by 22 or multiplication by 11 is asserted in the local integer ring or the residue
field. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

/-- The two literal parity position slices of either shore of a full
tagged field relation. The coordinates are not collapsed by support. -/
@[expose] def c22MatchedFieldInputSlice (d : FourierTag22 → C22MatchedCyclotomic11)
    (s : Fin 2) (r : ZMod 11) : C22MatchedCyclotomic11 :=
  d (.inr (c22ActualSiteAtCRT s r))

theorem c22MatchedFieldTaggedRelation_coordinate_channels (q : C22ProjectiveRoot)
    (d : FourierTag22 → C22MatchedCyclotomic11)
        (hd : C22MatchedFieldTaggedRelation d) (r : ZMod 11) :
    d (.inl (c22ActualSiteAtCRT 0 r)) =
      -fourierEval c22MatchedCyclotomic11Generator
        (fun x => c22MatchedFieldInputSlice d 0 x + c22MatchedFieldInputSlice d 1 x) r ∧
    d (.inl (c22ActualSiteAtCRT 1 r)) =
      -fourierEval c22MatchedCyclotomic11Generator
        (fun x => c22MatchedFieldInputSlice d 0 x - c22MatchedFieldInputSlice d 1 x) r := by
  let e := c22MatchedCyclotomic11Embedding q
  let w (k : FourierTag22) := e (d k)
  have hw : (∑ k : FourierTag22, w k • (c22PhysicalProjectiveDecone q).form k) = 0 :=
    (c22MatchedFieldTaggedRelation_iff_actual_map q d).mp hd
  have hMap (u : ZMod 11 → C22MatchedCyclotomic11) :
      e (fourierEval c22MatchedCyclotomic11Generator u r) =
        fourierEval (c22ActualCRTPrimeRoot q) (fun x => e (u x)) r := by
    simp only [fourierEval, map_sum, map_mul, map_pow, e, c22MatchedCyclotomic11Embedding_generator]
  have hCRT := c22ActualPositiveTransform_generic_channels q (c22ActualRelationFourierWord w) r
  constructor
  · apply c22MatchedCyclotomic11Embedding_injective q
    change w (.inl (c22ActualSiteAtCRT 0 r)) = e (-fourierEval c22MatchedCyclotomic11Generator
      (fun x => c22MatchedFieldInputSlice d 0 x + c22MatchedFieldInputSlice d 1 x) r)
    rw [c22Actual_coordinateCoeff_eq_neg_positiveTransform q w hw, hCRT.1, map_neg, hMap]
    simp only [c22ActualCRTParityWord, c22ActualRelationFourierWord, w,
        c22MatchedFieldInputSlice, e, map_add]
  · apply c22MatchedCyclotomic11Embedding_injective q
    change w (.inl (c22ActualSiteAtCRT 1 r)) = e (-fourierEval c22MatchedCyclotomic11Generator
      (fun x => c22MatchedFieldInputSlice d 0 x - c22MatchedFieldInputSlice d 1 x) r)
    rw [c22Actual_coordinateCoeff_eq_neg_positiveTransform q w hw, hCRT.2, map_neg, hMap]
    simp only [c22ActualCRTParityWord, c22ActualRelationFourierWord, w,
        c22MatchedFieldInputSlice, e, map_sub]

/-- Inverse of the negative positive transform, in the same named
characteristic-zero field. At no point is 22 inverted modulo eleven. -/
def c22MatchedFieldInputFromCoordinate (w : Fin 22 → C22MatchedCyclotomic11)
    (j : Fin 22) : C22MatchedCyclotomic11 :=
  -((22 : C22MatchedCyclotomic11)⁻¹) *
    fourierEval (c22MatchedCyclotomic11Generator⁻¹)
      (fun r => if c22ActualSiteParity j = 0 then
          w (c22ActualSiteAtCRT 0 r) + w (c22ActualSiteAtCRT 1 r)
        else w (c22ActualSiteAtCRT 0 r) - w (c22ActualSiteAtCRT 1 r))
      (c22ActualSiteResidue j)

theorem c22MatchedFieldInputFromCoordinate_recovers (q : C22ProjectiveRoot)
    (d : FourierTag22 → C22MatchedCyclotomic11)
        (hd : C22MatchedFieldTaggedRelation d) (j : Fin 22) :
    c22MatchedFieldInputFromCoordinate (fun a => d (.inl a)) j = d (.inr j) := by
  let ξ := c22MatchedCyclotomic11Generator
  let a := c22MatchedFieldInputSlice d 0
  let b := c22MatchedFieldInputSlice d 1
  let A := fourierEval ξ (fun x => a x + b x)
  let B := fourierEval ξ (fun x => a x - b x)
  let w (i : Fin 22) := d (.inl i)
  have hPrime : IsPrimitiveRoot ξ 11 := c22MatchedCyclotomic11Generator_isPrimitiveRoot q
  have hInverse := c22PrimeEleven_fourierEval_inverse_channels hPrime a b
  have hPlus : (fun x => w (c22ActualSiteAtCRT 0 x) + w (c22ActualSiteAtCRT 1 x)) =
      (fun x => -(A x + B x)) := by
    funext x
    obtain ⟨hA, hB⟩ := c22MatchedFieldTaggedRelation_coordinate_channels q d hd x
    change w (c22ActualSiteAtCRT 0 x) = -A x at hA
    change w (c22ActualSiteAtCRT 1 x) = -B x at hB
    rw [hA, hB]
    ring
  have hMinus : (fun x => w (c22ActualSiteAtCRT 0 x) - w (c22ActualSiteAtCRT 1 x)) =
      (fun x => -(A x - B x)) := by
    funext x
    obtain ⟨hA, hB⟩ := c22MatchedFieldTaggedRelation_coordinate_channels q d hd x
    change w (c22ActualSiteAtCRT 0 x) = -A x at hA
    change w (c22ActualSiteAtCRT 1 x) = -B x at hB
    rw [hA, hB]
    ring
  have hNeg (v : ZMod 11 → C22MatchedCyclotomic11) (r : ZMod 11) :
      fourierEval ξ⁻¹ (fun x => -v x) r = -(fourierEval ξ⁻¹ v r) := by
    simp only [fourierEval, neg_mul, Finset.sum_neg_distrib]
  have h22 : (22 : C22MatchedCyclotomic11) ≠ 0 := by norm_num
  have hAt : ∀ t : Fin 2, ∀ r : ZMod 11,
      c22MatchedFieldInputFromCoordinate w (c22ActualSiteAtCRT t r) =
        d (.inr (c22ActualSiteAtCRT t r)) := by
    rw [Fin.forall_fin_two]
    constructor
    · intro r
      rw [c22MatchedFieldInputFromCoordinate, c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue]
      simp only [ite_true]
      rw [hPlus]
      change -((22 : C22MatchedCyclotomic11)⁻¹) *
        fourierEval ξ⁻¹ (fun x => -(A x + B x)) r = a r
      rw [hNeg (fun x => A x + B x) r]
      have h := congrFun hInverse.1 r
      change fourierEval ξ⁻¹ (fun x => A x + B x) r = 22 * a r at h
      rw [h, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ h22, one_mul]
    · intro r
      rw [c22MatchedFieldInputFromCoordinate, c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue]
      simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rw [hMinus]
      change -((22 : C22MatchedCyclotomic11)⁻¹) *
        fourierEval ξ⁻¹ (fun x => -(A x - B x)) r = b r
      rw [hNeg (fun x => A x - B x) r]
      have h := congrFun hInverse.2 r
      change fourierEval ξ⁻¹ (fun x => A x - B x) r = 22 * b r at h
      rw [h, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ h22, one_mul]
  obtain ⟨⟨t, r⟩, rfl⟩ := c22ActualSiteCRTEquiv.symm.surjective j
  exact hAt t r

theorem c22MatchedFieldTaggedRelation_coordinate_injective (q : C22ProjectiveRoot)
    {u v : FourierTag22 → C22MatchedCyclotomic11}
    (hu : C22MatchedFieldTaggedRelation u) (hv : C22MatchedFieldTaggedRelation v)
    (h : ∀ i : Fin 22, u (.inl i) = v (.inl i)) : u = v := by
  funext k
  cases k with
  | inl i => exact h i
  | inr j =>
    exact (c22MatchedFieldInputFromCoordinate_recovers q u hu j).symm.trans
      ((congrArg (fun w => c22MatchedFieldInputFromCoordinate w j) (funext h)).trans
        (c22MatchedFieldInputFromCoordinate_recovers q v hv j))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
