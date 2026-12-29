module

public import Cyc22RankTwentyW1MinorityProjectionDetection
public import Cyc22ActualLocalBandlimitedReducedPolynomialCapacity
public import Cyc22ActualRankTwentyFixedFullSupportOutputMember
public import Cyc22ActualSameRootTwoDirectionDichotomy
public import Cyc22ActualRankTwentyDeltaOutputSigns
public import Cyc22ActualRankTwentyWidthElevenOrientation

public section

/-! Actual output residue degree budgets in the oriented (3,5) lane. The positive transform of
each actual output channel is the same physical Fourier input slice reflected on its frequency
key and scaled by -22 in the field. Only cardinality uses reflection. The actual local-word
capacity pulls the two 8/3 bounds back to degrees 7/2, before the separate literal w=1 minority
detection. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)
open C22MatchedJointNormalizedCRT (coefficientSupport mem_coefficientSupport)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

/-- Sum or difference of the two coordinate slices selected by the channel parity. -/
def c22MatchedFieldOutputPrimeChannel (d : FourierTag22 → C22MatchedCyclotomic11)
    (t : Fin 2) (r : ZMod 11) : C22MatchedCyclotomic11 :=
  d (.inl (c22ActualSiteAtCRT 0 r)) +
    (-1 : C22MatchedCyclotomic11)^t.val * d (.inl (c22ActualSiteAtCRT 1 r))

/-- The minus from the coordinate convention and both physical parity
slots are kept. The reflected index appears only in the field. -/
theorem c22MatchedFieldOutputPrimeChannel_positive_apply (q : C22ProjectiveRoot)
    (d : FourierTag22 → C22MatchedCyclotomic11) (hd : C22MatchedFieldTaggedRelation d)
    (t : Fin 2) (r : ZMod 11) :
    fourierEval c22MatchedCyclotomic11Generator (c22MatchedFieldOutputPrimeChannel d t) r =
      -(22 : C22MatchedCyclotomic11) * d (.inr (c22ActualSiteAtCRT t (-r))) := by
  let ξ := c22MatchedCyclotomic11Generator
  have hPrim : IsPrimitiveRoot ξ 11 := c22MatchedCyclotomic11Generator_isPrimitiveRoot q
  have hFold : ∀ s : Fin 2, c22MatchedFieldOutputPrimeChannel d s =
      (fun x => -(2 : C22MatchedCyclotomic11) *
          fourierEval ξ (c22MatchedFieldInputSlice d s) x) := by
    rw [Fin.forall_fin_two]
    constructor <;> funext x <;>
      obtain ⟨h0,h1⟩ := c22MatchedFieldTaggedRelation_coordinate_channels q d hd x
    · have hVal : (0 : Fin 2).val = 0 := rfl
      simp only [c22MatchedFieldOutputPrimeChannel,hVal,pow_zero,one_mul,h0,h1,ξ,fourierEval,
        add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      ring
    · have hVal : (1 : Fin 2).val = 1 := rfl
      simp only [c22MatchedFieldOutputPrimeChannel,hVal,pow_one,neg_one_mul,h0,h1,ξ,fourierEval,
        add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      ring
  have hScale (u : ZMod 11 → C22MatchedCyclotomic11) :
      fourierEval ξ (fun x => -(2 : C22MatchedCyclotomic11) * u x) r =
        -(2 : C22MatchedCyclotomic11) * fourierEval ξ u r := by
    simp only [fourierEval,Finset.mul_sum,mul_assoc]
  change fourierEval ξ (c22MatchedFieldOutputPrimeChannel d t) r = _
  rw [hFold t,hScale,c22_fourierEval_positive_twice ξ hPrim]
  simp only [c22MatchedFieldInputSlice]
  ring

theorem c22MatchedFieldOutputPrimeChannel_support_card_le (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (d : FourierTag22 → C22MatchedCyclotomic11)
    (hd : C22MatchedFieldTaggedRelation d) (hOff : ∀ k : FourierTag22, k ∉ E → d k = 0)
    (t : Fin 2) :
    (coefficientSupport (fourierEval c22MatchedCyclotomic11Generator
      (c22MatchedFieldOutputPrimeChannel d t))).card ≤
          (c22RankTwentySelectedFourierResidues E t).card := by
  let F := fourierEval c22MatchedCyclotomic11Generator (c22MatchedFieldOutputPrimeChannel d t)
  let U := c22RankTwentySelectedFourierResidues E t
  have hSub : coefficientSupport F ⊆ c22ReflectResidueMask U := by
    intro r hr
    have hNonzero := (mem_coefficientSupport F r).1 hr
    have hTag : Sum.inr (c22ActualSiteAtCRT t (-r)) ∈ E := by
      by_contra h
      apply hNonzero
      change fourierEval c22MatchedCyclotomic11Generator
          (c22MatchedFieldOutputPrimeChannel d t) r = 0
      rw [c22MatchedFieldOutputPrimeChannel_positive_apply q d hd,hOff _ h,mul_zero]
    exact (c22_mem_reflectResidueMask U r).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hTag⟩)
  exact (Finset.card_le_card hSub).trans_eq (c22_card_reflectResidueMask U)

private theorem c22_w1_opposite_sign (s : Fin 2) :
    (-1 : ZMod 11)^(c22RankTwentyOppositeParity s).val = -((-1 : ZMod 11)^s.val) := by
  revert s
  exact Fin.forall_fin_two.2 ⟨by decide,by decide⟩

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

theorem output_projection_degrees_of_eight_three (C : C22ActualLocalOutputTwoPlane P)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (s : Fin 2) (hEight : (c22RankTwentySelectedFourierResidues E s).card = 8)
    (hThree : (c22RankTwentySelectedFourierResidues E (c22RankTwentyOppositeParity s)).card = 3)
    (w : Fin 22 → ZMod 11)
    (hw : w ∈ Submodule.span (ZMod 11)
        ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11))) :
    C22InReducedPolynomialSpace 7 (c22RankTwentyOutputMajorityProjection s w) ∧
      C22InReducedPolynomialSpace 2 (c22RankTwentyOutputMinorityProjection s w) := by
  obtain ⟨u,v,hUV⟩ := (Submodule.mem_span_pair (R := ZMod 11)).mp hw
  let φ := c22MatchedCyclotomic11LocalToField q
  let ρ := c22MatchedCyclotomic11LocalResidueMap q
  let a : C22MatchedCyclotomic11AtResiduePrime q := u.val
  let b : C22MatchedCyclotomic11AtResiduePrime q := v.val
  have hA : ρ a = u := by simpa only [a,map_natCast] using ZMod.natCast_zmod_val u
  have hB : ρ b = v := by simpa only [b,map_natCast] using ZMod.natCast_zmod_val v
  have hW (j : Fin 22) : ρ (C.liftOutput a b j) = w j := by
    change ρ (a * C.chart.first j + b * C.chart.second j) = w j
    rw [map_add,map_mul,map_mul,hA,hB]
    exact congrFun hUV j
  let d := C.fieldTaggedLift a b
  obtain ⟨hd,hOff⟩ := C.fieldTaggedLift_relation_support hLeft hRight hRank a b
  let L (t : Fin 2) (r : ZMod 11) := C.liftOutput a b (c22ActualSiteAtCRT 0 r) +
    (-1 : C22MatchedCyclotomic11AtResiduePrime q)^t.val * C.liftOutput a b (c22ActualSiteAtCRT 1 r)
  have hLField (t : Fin 2) : φ ∘ L t = c22MatchedFieldOutputPrimeChannel d t := by
    funext r
    simp only [L,Function.comp_apply,map_add,map_mul,map_pow,map_neg,map_one,
      c22MatchedFieldOutputPrimeChannel,d,fieldTaggedLift,c22MatchedFieldTaggedFromCoordinate,φ]
  have hLResidue (t : Fin 2) (r : ZMod 11) :
      ρ (L t r) = w (c22ActualSiteAtCRT 0 r) +
          (-1 : ZMod 11)^t.val * w (c22ActualSiteAtCRT 1 r) := by
    simp only [L,map_add,map_mul,map_pow,map_neg,map_one,hW]
  have hCap (t : Fin 2) : C22InReducedPolynomialSpace
      ((c22RankTwentySelectedFourierResidues E t).card-1)
      (ρ ∘ L t) := by
    obtain ⟨f,hf,hEval⟩ := c22MatchedLocal_bandlimited_reducedPolynomial q (L t)
    change f.natDegree ≤
        (coefficientSupport (fourierEval c22MatchedCyclotomic11Generator (φ ∘ L t))).card-1 at hf
    rw [hLField t] at hf
    exact ⟨f,hf.trans (Nat.sub_le_sub_right
      (c22MatchedFieldOutputPrimeChannel_support_card_le q E d hd hOff t) 1),hEval⟩
  have hS := hCap s
  have hT := hCap (c22RankTwentyOppositeParity s)
  rw [hEight] at hS
  rw [hThree] at hT
  obtain ⟨f,hf,hF⟩ := hS
  obtain ⟨g,hg,hG⟩ := hT
  refine ⟨⟨f,hf,fun r => (hF r).trans (hLResidue s r)⟩,⟨g,hg,?_⟩⟩
  intro r
  rw [hG r]
  change ρ (L (c22RankTwentyOppositeParity s) r) = c22RankTwentyOutputMinorityProjection s w r
  simp only [hLResidue,c22_w1_opposite_sign,neg_mul,sub_eq_add_neg,
      c22RankTwentyOutputMinorityProjection]

/-- In the oriented r=3 lane the exact original 11 Fourier labels
give the 8/3 ordering, so the actual w1 receiver needs no supplied
degree or detection hypotheses. -/
theorem w1_output_caps_and_detection (C : C22ActualLocalOutputTwoPlane P)
    (S : C22RankTwentyW1OutputSites E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hThree : c22RankTwentyFourierMinoritySize E = 3) :
    ∃ s : Fin 2, (c22RankTwentySelectedFourierResidues E s).card = 8 ∧
      (c22RankTwentySelectedFourierResidues E (c22RankTwentyOppositeParity s)).card = 3 ∧
      (∀ w : Fin 22 → ZMod 11,
        w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) →
        C22InReducedPolynomialSpace 7 (c22RankTwentyOutputMajorityProjection s w) ∧
          C22InReducedPolynomialSpace 2 (c22RankTwentyOutputMinorityProjection s w)) ∧
      (∀ w : Fin 22 → ZMod 11,
        w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) →
        c22RankTwentyOutputMinorityProjection s w = 0 → w = 0) := by
  let M₀ := (c22RankTwentySelectedFourierResidues E 0).card
  let M₁ := (c22RankTwentySelectedFourierResidues E 1).card
  have hMin : min M₀ M₁ = 3 := hThree
  have hAdd : M₀ + M₁ = 11 := (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight
  have hChoose : ∃ s : Fin 2, (c22RankTwentySelectedFourierResidues E s).card = 8 ∧
      (c22RankTwentySelectedFourierResidues E (c22RankTwentyOppositeParity s)).card = 3 := by
    rcases le_total M₀ M₁ with h | h
    · have h₀ : M₀ = 3 := (min_eq_left h).symm.trans hMin
      have h₁ : M₁ = 8 := by omega
      refine ⟨1,h₁,?_⟩
      rw [show c22RankTwentyOppositeParity (1 : Fin 2) = 0 by decide]
      exact h₀
    · have h₁ : M₁ = 3 := (min_eq_right h).symm.trans hMin
      have h₀ : M₀ = 8 := by omega
      refine ⟨0,h₀,?_⟩
      rw [show c22RankTwentyOppositeParity (0 : Fin 2) = 1 by decide]
      exact h₁
  obtain ⟨s,hEight,hMinor⟩ := hChoose
  let caps := C.output_projection_degrees_of_eight_three hLeft hRight hRank s hEight hMinor
  exact ⟨s,hEight,hMinor,caps,
    C.w1_minority_detects_of_majority_degree S s (fun w hw => (caps w hw).1)⟩

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
