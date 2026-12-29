module

public import Cyc22ActualRankTwentyPositiveOutputChannels
public import Cyc22RankTwentyLocalRigidReadback
public import Cyc22ActualRankTwentyWidthElevenOrientation

public section

/-! One exact primitive local output word, with its full-support characteristic-zero tagged
lift, supplies L17's readback when the coordinate shore has the strictly smaller minority. Sign
and degree constraints concern the *same* local residue. Reflected Fourier keys occur only in
the field budget computation. No reduced two-plane, gap, overlap or classification is asserted
here. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

private theorem c22_rankTwenty_reflect_nonempty (U : Finset (ZMod 11)) (h : U.Nonempty) :
    (c22ReflectResidueMask U).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨-x, (c22_mem_reflectResidueMask U (-x)).mpr (by simpa only [neg_neg] using hx)⟩

theorem c22Actual_rankTwenty_outputLift_readback_of_coordinate_smaller
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hFourierLive : ∀ t : Fin 2, (c22RankTwentySelectedFourierResidues E t).Nonempty)
    (hOrder : c22RankTwentyCoordinateMinoritySize E < c22RankTwentyFourierMinoritySize E)
    (z : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q)
    (hPrimitive : ∃ k : Fin 22, c22MatchedCyclotomic11LocalResidueMap q (z k) ≠ 0)
    (d : FourierTag22 → C22MatchedCyclotomic11) (hRel : C22MatchedFieldTaggedRelation d)
    (hFull : ∀ i, d i ≠ 0 ↔ i ∈ E)
    (hAt : ∀ k, c22MatchedCyclotomic11LocalToField q (z k) = d (Sum.inl k)) :
    C22RankTwentyReducedFullLiftReadback (c22RankTwentyFourierMinoritySize E)
      (fun r => c22MatchedCyclotomic11LocalResidueMap q (z (c22ActualSiteAtCRT 0 r)),
        fun r => c22MatchedCyclotomic11LocalResidueMap q (z (c22ActualSiteAtCRT 1 r))) := by
  classical
  let φ := c22MatchedCyclotomic11LocalToField q
  let ρ := c22MatchedCyclotomic11LocalResidueMap q
  let a (r : ZMod 11) := z (c22ActualSiteAtCRT 0 r)
  let b (r : ZMod 11) := z (c22ActualSiteAtCRT 1 r)
  have hPrim : ∃ r, ρ (a r) ≠ 0 ∨ ρ (b r) ≠ 0 := by
    obtain ⟨k, hk⟩ := hPrimitive
    obtain ⟨⟨s,r⟩, hr⟩ := c22ActualSiteCRTEquiv.symm.surjective k
    change c22ActualSiteAtCRT s r = k at hr
    rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) s with h | h
    · refine ⟨r, Or.inl ?_⟩
      change ρ (z (c22ActualSiteAtCRT 0 r)) ≠ 0
      rw [← h, hr]
      exact hk
    · refine ⟨r, Or.inr ?_⟩
      change ρ (z (c22ActualSiteAtCRT 1 r)) ≠ 0
      rw [← h, hr]
      exact hk
  have hMapNe (t : C22MatchedCyclotomic11AtResiduePrime q) (ht : ρ t ≠ 0) : φ t ≠ 0 := by
    intro hz
    have ht0 : t = 0 :=
      c22MatchedCyclotomic11LocalToField_injective q (hz.trans (map_zero φ).symm)
    exact ht (by rw [ht0, map_zero])
  have hFieldLive : ∃ r, φ (a r) ≠ 0 ∨ φ (b r) ≠ 0 := by
    obtain ⟨r, hr⟩ := hPrim
    exact ⟨r, hr.elim (fun h => Or.inl (hMapNe _ h)) (fun h => Or.inr (hMapNe _ h))⟩
  obtain ⟨W⟩ := c22_exists_matchedJointNormalizedCRT q
    (fun r => φ (a r)) (fun r => φ (b r)) hFieldLive
  obtain ⟨hL0, hL1, _, _, hFreq0, hFreq1⟩ := W.exact_field_zero_patterns
  have hA : W.leftSupport = c22RankTwentySelectedCoordinateResidues E 0 := by
    ext r
    simp only [C22MatchedJointNormalizedCRT.mem_coefficientSupport,
      c22RankTwentySelectedCoordinateResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    refine (not_congr (hL0 r)).trans ?_
    simpa only [φ, a, hAt] using hFull (Sum.inl (c22ActualSiteAtCRT 0 r))
  have hB : W.rightSupport = c22RankTwentySelectedCoordinateResidues E 1 := by
    ext r
    simp only [C22MatchedJointNormalizedCRT.mem_coefficientSupport,
      c22RankTwentySelectedCoordinateResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    refine (not_congr (hL1 r)).trans ?_
    simpa only [φ, b, hAt] using hFull (Sum.inl (c22ActualSiteAtCRT 1 r))
  have hPlus (r : ZMod 11) :
      fourierEval c22MatchedCyclotomic11Generator (fun x => φ (a x) + φ (b x)) r =
        (-22 : C22MatchedCyclotomic11) * c22MatchedFieldInputSlice d 0 (-r) := by
    simpa only [φ, a, b, hAt, c22RankTwentyMatchedOutputSlice] using
      (c22_rankTwenty_positive_fourier_of_matched_output_channels q d hRel r).1
  have hMinus (r : ZMod 11) :
      fourierEval c22MatchedCyclotomic11Generator (fun x => φ (a x) - φ (b x)) r =
        (-22 : C22MatchedCyclotomic11) * c22MatchedFieldInputSlice d 1 (-r) := by
    simpa only [φ, a, b, hAt, c22RankTwentyMatchedOutputSlice] using
      (c22_rankTwenty_positive_fourier_of_matched_output_channels q d hRel r).2
  have h22 : (-22 : C22MatchedCyclotomic11) ≠ 0 := by norm_num
  have hU : W.plusFrequencySupport =
      c22ReflectResidueMask (c22RankTwentySelectedFourierResidues E 0) := by
    ext r
    simp only [C22MatchedJointNormalizedCRT.mem_coefficientSupport, c22_mem_reflectResidueMask,
      c22RankTwentySelectedFourierResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    refine (not_congr (hFreq0 r)).trans ?_
    rw [hPlus r]
    exact ⟨fun h => (hFull _).mp (fun hz => h (by rw [c22MatchedFieldInputSlice, hz, mul_zero])),
      fun h => mul_ne_zero h22 ((hFull _).mpr h)⟩
  have hV : W.minusFrequencySupport =
      c22ReflectResidueMask (c22RankTwentySelectedFourierResidues E 1) := by
    ext r
    simp only [C22MatchedJointNormalizedCRT.mem_coefficientSupport, c22_mem_reflectResidueMask,
      c22RankTwentySelectedFourierResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    refine (not_congr (hFreq1 r)).trans ?_
    rw [hMinus r]
    exact ⟨fun h => (hFull _).mp (fun hz => h (by rw [c22MatchedFieldInputSlice, hz, mul_zero])),
      fun h => mul_ne_zero h22 ((hFull _).mpr h)⟩
  have hDichotomy := W.reducedSupportDichotomy_of_capacity
    (hU.symm ▸ c22_rankTwenty_reflect_nonempty _ (hFourierLive 0))
    (hV.symm ▸ c22_rankTwenty_reflect_nonempty _ (hFourierLive 1)) W.reducedPolynomialCapacity
  have hInSum := (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft
  have hOutSum := (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight
  have hRigid : C22ReducedChannelsCoincident W.plusReduced W.minusReduced := by
    unfold C22MatchedJointNormalizedCRT.ReducedSupportDichotomy at hDichotomy
    simp only [hA, hB, hU, hV, c22_card_reflectResidueMask, hInSum, hOutSum] at hDichotomy
    rcases hDichotomy with ⟨h, _⟩ | ⟨_, hBad⟩
    · exact h
    · change c22RankTwentyFourierMinoritySize E + 12 ≤
        c22RankTwentyCoordinateMinoritySize E + 11 at hBad
      omega
  have hBudget : min W.plusFrequencySupport.card W.minusFrequencySupport.card =
      c22RankTwentyFourierMinoritySize E := by
    simp only [hU, hV, c22_card_reflectResidueMask, c22RankTwentyFourierMinoritySize]
  exact c22Actual_rankTwenty_local_fullLiftReadback_of_globalFrame q a b hPrim W
    (c22RankTwentyFourierMinoritySize E) hBudget hRigid

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
