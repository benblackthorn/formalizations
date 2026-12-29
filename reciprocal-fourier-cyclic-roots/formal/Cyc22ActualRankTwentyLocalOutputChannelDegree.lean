module

public import Cyc22ActualRankTwentyPositiveOutputChannels
public import Cyc22ActualLocalBandlimitedReducedPolynomialCapacity
public import Cyc22ActualRankTwentyDeltaFromTwoRelations

public section

/-! Actual local output-channel reduced degree at the original keys. Add or subtract the two
literal coordinate output slices without dividing by 2 in the local ring. The same-root positive
transform over the field has support contained in the reflection of the specified original
Fourier input parity. The local capacity theorem then gives the exact residue polynomial degree
bound on unchanged output sites. This holds for every supported field relation, not only a
full-support lift. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)
open C22MatchedJointNormalizedCRT (coefficientSupport mem_coefficientSupport)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

/-- Literal even-plus-odd, or even-minus-odd, of actual output
coefficients. These detect the corresponding original input slots. -/
@[expose] def c22Rank20LocalOutputSignedChannel (q : C22ProjectiveRoot)
    (w : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q) (s : Fin 2) (x : ZMod 11) :
    C22MatchedCyclotomic11AtResiduePrime q :=
  if s = 0 then w (c22ActualSiteAtCRT 0 x) + w (c22ActualSiteAtCRT 1 x)
  else w (c22ActualSiteAtCRT 0 x) - w (c22ActualSiteAtCRT 1 x)

theorem c22Rank20_localOutputSignedChannel_reduced_degree
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (d : FourierTag22 → C22MatchedCyclotomic11) (hRel : C22MatchedFieldTaggedRelation d)
    (hSelected : ∀ i : FourierTag22, i ∉ E → d i = 0)
    (w : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q)
    (hOutput : ∀ k : Fin 22, c22MatchedCyclotomic11LocalToField q (w k) = d (Sum.inl k))
    (s : Fin 2) (n : ℕ) (hWidth : (c22RankTwentySelectedFourierResidues E s).card ≤ n+1) :
    C22InReducedPolynomialSpace n
      (c22MatchedCyclotomic11LocalResidueMap q ∘ c22Rank20LocalOutputSignedChannel q w s) := by
  classical
  let phi := c22MatchedCyclotomic11LocalToField q
  let G := c22Rank20LocalOutputSignedChannel q w s
  let F := fourierEval c22MatchedCyclotomic11Generator (phi ∘ G)
  let S := c22RankTwentySelectedFourierResidues E s
  have hMap : phi ∘ G =
      if s=0 then (fun x => c22RankTwentyMatchedOutputSlice d 0 x +
        c22RankTwentyMatchedOutputSlice d 1 x) else
      (fun x => c22RankTwentyMatchedOutputSlice d 0 x - c22RankTwentyMatchedOutputSlice d 1 x) := by
    funext x
    by_cases h : s=0
    · simp only [phi,G,Function.comp_apply,c22Rank20LocalOutputSignedChannel,ite_eq_left h,
        map_add,hOutput,c22RankTwentyMatchedOutputSlice]
    · simp only [phi,G,Function.comp_apply,c22Rank20LocalOutputSignedChannel,ite_eq_right h,
        map_sub,hOutput,c22RankTwentyMatchedOutputSlice]
  have hFourier (y : ZMod 11) :
      F y = (-22 : C22MatchedCyclotomic11) * c22MatchedFieldInputSlice d s (-y) := by
    change fourierEval c22MatchedCyclotomic11Generator (phi ∘ G) y = _
    rw [hMap]
    have hCases : s = 0 ∨ s = 1 := (by decide : ∀ u : Fin 2, u=0 ∨ u=1) s
    rcases hCases with h | h
    · simpa only [h,ite_true] using
        (c22_rankTwenty_positive_fourier_of_matched_output_channels q d hRel y).1
    · simpa only [h,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
        (c22_rankTwenty_positive_fourier_of_matched_output_channels q d hRel y).2
  have hSub : coefficientSupport F ⊆ S.image (fun z => -z) := by
    intro y hy
    have hn := (mem_coefficientSupport F y).mp hy
    have hd : d (Sum.inr (c22ActualSiteAtCRT s (-y))) ≠ 0 := by
      intro h
      exact hn (by rw [hFourier,c22MatchedFieldInputSlice,h,mul_zero])
    have hS : -y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      by_contra h
      exact hd (hSelected _ h)⟩
    exact Finset.mem_image.mpr ⟨-y,hS,neg_neg y⟩
  have hNeg : Function.Injective (fun z : ZMod 11 => -z) := by
    intro x y h
    simpa only [neg_neg] using congrArg (fun z : ZMod 11 => -z) h
  have hCard : (coefficientSupport F).card ≤ n+1 := by
    have h := Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ hNeg] at h
    exact h.trans hWidth
  obtain ⟨p,hp,hEval⟩ := c22MatchedLocal_bandlimited_reducedPolynomial q G
  have hDegree : (coefficientSupport F).card-1 ≤ n := by omega
  exact ⟨p,hp.trans hDegree,hEval⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
