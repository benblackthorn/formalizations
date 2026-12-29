module

public import Cyc22ActualRankTwentyDeltaFromTwoRelations
public import Cyc22ActualTwoCutRelationZeroExtension
public import Cyc22RankTwentyDisjointPaleyLiftsOfRawPlane
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! The original rank-twenty relation kernel over ℂ projects injectively to either literal
Fourier parity. Zero projection on the selected B-parity would make a pure relation, already
impossible on an actual width-eleven proper balanced cyclic flat. The image on the literal B
subtype therefore still has dimension two. Every vector of that image comes from an original
relation, so the actual same-q CRT output support vanishings hold for all of it, not only for
full-support lifts. No reduced moment condition, other oriented rank case, numerical claim,
build, or data. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

/-- Both original input parities may be used; the actual coordinate
output masks are always the literal even/odd ones. -/
theorem c22Actual_rankTwenty_exists_raw_literal_B_plane
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (aTag bTag : Fin 2) (hTags : aTag ≠ bTag) :
    let A := c22RankTwentySelectedFourierResidues E aTag
    let B := c22RankTwentySelectedFourierResidues E bTag
    let U := c22RankTwentySelectedCoordinateResidues E 0
    let V := c22RankTwentySelectedCoordinateResidues E 1
    ∃ P : Submodule ℂ (↥B → ℂ), Module.finrank ℂ P = 2 ∧
      C22Rank20RawLiteralSpectralLifts (c22ActualCRTPrimeRoot q) A B U V P := by
  classical
  intro A B U V
  let D := c22PhysicalProjectiveDecone q
  let v (j : ↥E) : C22ProjectiveForm := D.form j.val
  let L := Fintype.linearCombination ℂ v
  let bLabel (x : ↥B) : ↥E :=
    ⟨Sum.inr (c22ActualSiteAtCRT bTag x.val),(Finset.mem_filter.mp x.property).2⟩
  let G : L.ker →ₗ[ℂ] (↥B → ℂ) :=
    { toFun := fun z x => z.val (bLabel x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hOther (s : Fin 2) (hs : s ≠ aTag) : s = bTag :=
    (by decide : ∀ a b s : Fin 2, a ≠ b → s ≠ a → s = b) aTag bTag s hTags hs
  have hG : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    let d := zeroExtend22 E z.val
    have hRel : (∑ t : FourierTag22, d t • D.form t) = 0 :=
      (c22Actual_zeroExtend22_form_sum q E z.val).trans (LinearMap.mem_ker.mp z.property)
    have hSel : ∀ j : FourierTag22, d j ≠ 0 → j ∈ E :=
      c22Actual_zeroExtend22_support_subset E z.val
    have hPure (j : Fin 22) (hj : d (Sum.inr j) ≠ 0) : j.val % 2 = aTag.val := by
      by_contra hBad
      have hParity : c22ActualSiteParity j = bTag :=
        hOther _ (fun h => hBad (congrArg Fin.val h))
      let r := c22ActualSiteResidue j
      have hAt : c22ActualSiteAtCRT bTag r = j := by
        have he : c22ActualSiteAtCRT (c22ActualSiteParity j) r = j :=
          c22ActualSiteCRTEquiv.left_inv j
        simpa only [hParity] using he
      have hB : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [hAt]
        exact hSel _ hj⟩
      let x : ↥B := ⟨r,hB⟩
      have hRead : d (Sum.inr (c22ActualSiteAtCRT bTag r)) = G z x :=
        c22Actual_zeroExtend22_apply_selected E z.val (bLabel x)
      exact hj ((congrArg (fun k : Fin 22 => d (Sum.inr k)) hAt.symm).trans
        (hRead.trans (congrFun hz x)))
    have hD0 : d = 0 :=
      c22Actual_pureFourierRelation_eq_zero_of_properBalancedCyclicFlat_of_fourierWidth_le_eleven
        q E hCyc hRight.le d aTag hRel hSel hPure
    apply Subtype.ext
    funext j
    exact (c22Actual_zeroExtend22_apply_selected E z.val j).symm.trans (congrFun hD0 j.val)
  let : FiniteDimensional ℂ (↥E → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥E)
  have hCard : E.card = 22 := by rw [← Finset.card_toLeft_add_card_toRight,hLeft,hRight]
  have hRange : Module.finrank ℂ L.range = D.centralRank E :=
    congrArg (fun F : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ F)
      (Fintype.range_linearCombination ℂ v)
  have hSource : Module.finrank ℂ (↥E → ℂ) = 22 :=
    ((Module.finrank_pi ℂ).trans (Fintype.card_coe E)).trans hCard
  have hNull := LinearMap.finrank_range_add_finrank_ker L
  have hSelectedRank : D.centralRank E = 20 := hRank
  rw [hRange,hSource,hSelectedRank] at hNull
  have hDdim : Module.finrank ℂ L.ker = 2 := by omega
  let P := G.range
  refine ⟨P,(LinearMap.finrank_range_of_inj hG).trans hDdim,?_⟩
  intro c hc
  obtain ⟨z,hzc⟩ := LinearMap.mem_range.mp hc
  let d := zeroExtend22 E z.val
  have hRel : (∑ t : FourierTag22, d t • D.form t) = 0 :=
    (c22Actual_zeroExtend22_form_sum q E z.val).trans (LinearMap.mem_ker.mp z.property)
  have hSel : ∀ j : FourierTag22, d j ≠ 0 → j ∈ E :=
    c22Actual_zeroExtend22_support_subset E z.val
  let a := c22RankTwentyFourierSlice d aTag
  let b := c22RankTwentyFourierSlice d bTag
  let a0 := c22RankTwentyFourierSlice d 0
  let b1 := c22RankTwentyFourierSlice d 1
  let xi := c22ActualCRTPrimeRoot q
  have hIn (s : Fin 2) (r : ZMod 11) (hr : r ∉ c22RankTwentySelectedFourierResidues E s) :
      c22RankTwentyFourierSlice d s r = 0 := by
    by_contra h
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSel _ h⟩)
  have hCoord (s : Fin 2) (r : ZMod 11) (hr : r ∉ c22RankTwentySelectedCoordinateResidues E s) :
      d (Sum.inl (c22ActualSiteAtCRT s r)) = 0 := by
    by_contra h
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSel _ h⟩)
  have hPlus0 (r : ZMod 11) (hr : r ∉ U) : fourierEval xi (fun x => a0 x+b1 x) r = 0 := by
    have hAt := c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel (c22ActualSiteAtCRT 0 r)
    rw [(c22ActualPositiveTransform_generic_channels q (c22ActualRelationFourierWord d) r).1] at hAt
    exact neg_eq_zero.mp (hAt.symm.trans (hCoord 0 r hr))
  have hMinus0 (r : ZMod 11) (hr : r ∉ V) : fourierEval xi (fun x => a0 x-b1 x) r = 0 := by
    have hAt := c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel (c22ActualSiteAtCRT 1 r)
    rw [(c22ActualPositiveTransform_generic_channels q (c22ActualRelationFourierWord d) r).2] at hAt
    exact neg_eq_zero.mp (hAt.symm.trans (hCoord 1 r hr))
  have hOrders : (aTag = 0 ∧ bTag = 1) ∨ (aTag = 1 ∧ bTag = 0) :=
    (by decide : ∀ s t : Fin 2, s ≠ t → (s=0 ∧ t=1) ∨ (s=1 ∧ t=0)) aTag bTag hTags
  refine ⟨a,b,hIn aTag,hIn bTag,?_,?_,?_⟩
  · intro x
    exact (c22Actual_zeroExtend22_apply_selected E z.val (bLabel x)).trans (congrFun hzc x)
  · intro r hr
    have hWords : (fun x => a x+b x) = (fun x => a0 x+b1 x) := by
      funext x
      rcases hOrders with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;>
        simp only [a,b,a0,b1,hs,ht,add_comm]
    rw [hWords]
    exact hPlus0 r hr
  · intro r hr
    rcases hOrders with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · simpa only [a,b,a0,b1,hs,ht] using hMinus0 r hr
    · have hEq : fourierEval xi a0 r = fourierEval xi b1 r := by
        have hz0 := hMinus0 r hr
        rw [c22_fourierEval_sub] at hz0
        exact sub_eq_zero.mp hz0
      have ha1 : a = b1 := by simp only [a,b1,hs]
      have hb0 : b = a0 := by simp only [b,a0,ht]
      rw [c22_fourierEval_sub,ha1,hb0,hEq,sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
