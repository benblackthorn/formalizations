module

public import Cyc22OneRepeatCircularActual
public import Cyc22BandEightOneRepeatNormalizedShape
public import Cyc22BandEightOneRepeatAffineRoot

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Polynomial
open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols inverseEvaluationRoot)
open RF.CyclicRootRoles.At22.OneRepeatCircular
  (constantBuckets detTerms)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

private def imageKeys (S : Finset K) (f : K → K) (hf : Function.Injective f) :
    ↥S ≃ ↥(S.image f) := by
  classical
  let toImage : ↥S → ↥(S.image f) := fun u =>
    ⟨f u.val,Finset.mem_image.mpr ⟨u.val,u.property,rfl⟩⟩
  refine Equiv.ofBijective toImage ⟨?_,?_⟩
  · intro a b eq
    exact Subtype.ext (hf (congrArg Subtype.val eq))
  · intro u
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp u.property
    exact ⟨⟨v,hv⟩,Subtype.ext eq⟩

private theorem imageKeys_inv_read (S : Finset K) (f : K → K)
    (hf : Function.Injective f) (u : ↥(S.image f)) :
    f (((imageKeys S f hf).symm u).val) = u.val :=
  congrArg Subtype.val ((imageKeys S f hf).apply_symm_apply u)

private theorem affine_unscale {l r x t : K} (lr : l ≠ r)
    (ht : oneRepeatEndpointNormalize l r x = t) :
    x = (l+r)/2+((r-l)/2)*t := by
  have nz : (r-l)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm lr)) (by decide)
  unfold oneRepeatEndpointNormalize at ht
  have m := (div_eq_iff nz).mp ht
  calc
    x = (l+r)/2+(x-(l+r)/2) := by ring
    _ = _ := by rw [m,mul_comm t]

/-- Exact integer cyclic determinant condition on the canonical concrete
chart. It makes no reference to any modular false positives. -/
@[expose] def OneRepeatNormalizedChart.circularIntegerZero (A : OneRepeatNormalizedChart) : Prop :=
  ∃ hz : A.Z.card = 5, ∃ ha : A.H.card = 4,
    constantBuckets (detTerms 5 (circularBorder A.h (10 : K) (1 : K)
      (fun i => (ascendingKeys A.Z hz i).val) (fun i => (ascendingKeys A.H ha i).val)))

/-- Actual native positivity forces exact integer bucket constancy on the
ascending normalized chart. Pull both ascending label orders back along
their affine maps before applying the original determinant theorem;
that preserves all physical tags and avoids an order convention premise. -/
theorem NativeLabels.positive_circularIntegerZero
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
    (⟨((keys U α)ᶜ).image R,T h,
      (omittedCols (keys V β) (keys V (opp β))).image T⟩ :
      OneRepeatNormalizedChart).circularIntegerZero := by
  classical
  let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
  let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
  let Z := (keys U α)ᶜ
  let H := omittedCols (keys V β) (keys V (opp β))
  let N := keys V (opp β)
  let Z' := Z.image R
  let H' := H.image T
  let h' := T h
  let N' := insert h' ({-1,1} : Finset K)
  let δ := ((L.y 0).val+(L.y 1).val)/2
  let y := ((L.y 1).val-(L.y 0).val)/2
  let c := ((L.e 0).val+(L.e 1).val)/2
  let d := ((L.e 1).val-(L.e 0).val)/2
  have rInj := oneRepeatEndpointNormalize_inj L.distinctY
  have tInj := oneRepeatEndpointNormalize_inj L.distinctE
  have ynz : y ≠ 0 := div_ne_zero (sub_ne_zero.mpr L.distinctY.symm) (by decide)
  have dnz : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr L.distinctE.symm) (by decide)
  have cardZ : Z'.card = 5 := by
    rw [show Z' = Z.image R from rfl,Finset.card_image_of_injective _ rInj,
      ← Fintype.card_coe,← Fintype.card_congr L.z]
    decide
  have cardH : H'.card = 4 := by
    rw [show H' = H.image T from rfl,Finset.card_image_of_injective _ tInj,
      ← Fintype.card_coe,← Fintype.card_congr L.a]
    decide
  let z' := ascendingKeys Z' cardZ
  let a' := ascendingKeys H' cardH
  let z := z'.trans (imageKeys Z R rInj).symm
  let a := a'.trans (imageKeys H T tInj).symm
  have sz (i : Fin 5) : (z i).val = δ+y*(z' i).val :=
    affine_unscale L.distinctY (imageKeys_inv_read Z R rInj (z' i))
  have sa (i : Fin 4) : (a i).val = c+d*(a' i).val :=
    affine_unscale L.distinctE (imageKeys_inv_read H T tInj (a' i))
  have ry := oneRepeatEndpointNormalize_ends L.distinctY
  have ct := oneRepeatEndpointNormalize_ends L.distinctE
  have yl : (L.y 0).val = δ+y*(-1) := affine_unscale L.distinctY ry.1
  have yr : (L.y 1).val = δ+y*1 := affine_unscale L.distinctY ry.2
  have vl : (L.e 0).val = c+d*(-1) := affine_unscale L.distinctE ct.1
  have vr : (L.e 1).val = c+d*1 := affine_unscale L.distinctE ct.2
  have rep : h = c+d*h' := affine_unscale L.distinctE rfl
  have hn : N.erase (c+d*h') = {c+d*(-1),c+d*1} := by
    rw [← rep,← vl,← vr]
    exact L.exclusive
  have not0 : h' ≠ -1 := fun e => L.notShared 0 (tInj (ct.1.trans e.symm))
  have not1 : h' ≠ 1 := fun e => L.notShared 1 (tInj (ct.2.trans e.symm))
  have hn' : N'.erase h' = {-1,1} := by
    ext u
    change u ∈ (insert h' ({-1,1} : Finset K)).erase h' ↔ u ∈ ({-1,1} : Finset K)
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨ne,e | e⟩
      · exact (ne e).elim
      · exact e
    · intro e
      refine ⟨?_,Or.inr e⟩
      rcases e with e | e
      · rw [e]; exact Ne.symm not0
      · rw [e]; exact Ne.symm not1
  have exactZero :=
    integralBordered_eval_zero_of_positive q positive α β h (L.y 0).val (L.y 1).val
      L.distinctY L.short shared z a
  have original :
      aeval (inverseEvaluationRoot q)
        (integralBordered N (c+d*h') (δ+y*(-1)) (δ+y*1) z a).det = 0 := by
    rw [← rep,← yl,← yr]
    exact exactZero
  obtain ⟨q',phase⟩ := exists_affine_phase_root q ynz dnz
  have normalized :=
    (affine_bordered_zero_iff q q' phase ynz dnz δ c h' z a z' a' sz sa hn hn').mp original
  have circ := (circularBorder_det_zero_iff q h' (-1) 1 (by decide) hn' z' a').mp normalized
  exact ⟨cardZ,cardH,circ⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
