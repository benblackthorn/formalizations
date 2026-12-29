module

public import Cyc22ActualRankTwentyParitySizes
public import Cyc22ActualCyclicFlatFullSupportRelation
public import Cyc22ActualSameRootTwoDirectionDichotomy

public section

/-! C22 rank twenty, width eleven: just the two-direction orientation of the literal smaller
parities. Reverse reflection is used only in comparing support counts. Both residue frames are
jointly live in their own direction. No cap-ten result is applied to an 11+11 relation. This
does not prove a two-dimensional reduced gap or discard either of the gap-one size patterns. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

/-- Smaller cardinality of the two selected Fourier parity sets. -/
abbrev c22RankTwentyFourierMinoritySize (E : Finset FourierTag22) : ℕ :=
  min (c22RankTwentySelectedFourierResidues E 0).card
    (c22RankTwentySelectedFourierResidues E 1).card

/-- Smaller cardinality of the two selected coordinate parity sets. -/
abbrev c22RankTwentyCoordinateMinoritySize (E : Finset FourierTag22) : ℕ :=
  min (c22RankTwentySelectedCoordinateResidues E 0).card
    (c22RankTwentySelectedCoordinateResidues E 1).card

/-- Opposite rigidity choices according to the strict ordering of the two widths. -/
@[expose] def C22RankTwentyWidthElevenOrientation (r e : ℕ) (F R : Prop) : Prop :=
  (r < e ∧ F ∧ ¬ R) ∨ (e < r ∧ ¬ F ∧ R)

theorem c22_rankTwenty_widthEleven_orientation_from_branches (r e : ℕ) (F R : Prop)
    (hFor : (F ∧ r + 12 ≤ 11 + e) ∨ (¬ F ∧ e + 12 ≤ r + 11))
    (hRev : (R ∧ e + 12 ≤ 11 + r) ∨ (¬ R ∧ r + 12 ≤ e + 11)) :
    C22RankTwentyWidthElevenOrientation r e F R := by
  unfold C22RankTwentyWidthElevenOrientation
  rcases c22_support_dichotomy_branches_opposite 11 r 11 e F R (by decide) hFor hRev with
    h | h
  · have hBound : r + 12 ≤ 11 + e := hFor.elim And.right (fun hN => (hN.1 h.1).elim)
    exact Or.inl ⟨by omega, h.1, h.2⟩
  · have hBound : e + 12 ≤ 11 + r := hRev.elim And.right (fun hN => (hN.1 h.2).elim)
    exact Or.inr ⟨by omega, h.1, h.2⟩

/-- Use any of the exact jointly normalized frames of the supplied
full-support original relation, not a normalization of a truncated
or merely supported word. -/
theorem c22Actual_widthEleven_orientation_of_fullSelectedTagFrame
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (d : FourierTag22 → ℂ) (hFull : ∀ i, d i ≠ 0 ↔ i ∈ E)
    (hFourierLive : ∀ s : Fin 2, (c22RankTwentySelectedFourierResidues E s).Nonempty)
    (hCoordinateLive : ∀ s : Fin 2, (c22RankTwentySelectedCoordinateResidues E s).Nonempty)
    {a b : ZMod 11 → C22MatchedCyclotomic11} (W : C22MatchedJointNormalizedCRT q a b)
    (hPatterns : W.HasOriginalTagPatterns d) :
    ∃ V : C22MatchedJointNormalizedCRT q W.reverseInputPlus W.reverseInputMinus,
      C22RankTwentyWidthElevenOrientation (c22RankTwentyFourierMinoritySize E)
        (c22RankTwentyCoordinateMinoritySize E)
        (C22ReducedChannelsCoincident W.plusReduced W.minusReduced)
        (C22ReducedChannelsCoincident V.plusReduced V.minusReduced) := by
  classical
  have hIn (s : Fin 2) :
      C22MatchedJointNormalizedCRT.coefficientSupport
        (fun r => d (Sum.inr (c22ActualSiteAtCRT s r))) =
        c22RankTwentySelectedFourierResidues E s := by
    ext r
    simpa only [C22MatchedJointNormalizedCRT.mem_coefficientSupport,
      c22RankTwentySelectedFourierResidues, Finset.mem_filter, Finset.mem_univ, true_and] using
        hFull (Sum.inr (c22ActualSiteAtCRT s r))
  have hOut (s : Fin 2) :
      C22MatchedJointNormalizedCRT.coefficientSupport
        (fun r => d (Sum.inl (c22ActualSiteAtCRT s r))) =
        c22RankTwentySelectedCoordinateResidues E s := by
    ext r
    simpa only [C22MatchedJointNormalizedCRT.mem_coefficientSupport,
      c22RankTwentySelectedCoordinateResidues, Finset.mem_filter, Finset.mem_univ, true_and] using
        hFull (Sum.inl (c22ActualSiteAtCRT s r))
  obtain ⟨ha, hb, hu, hv⟩ := W.originalTagSupport_readback d hPatterns
  have hA := ha.trans (hIn 0)
  have hB := hb.trans (hIn 1)
  have hU := hu.trans (hOut 0)
  have hV := hv.trans (hOut 1)
  obtain ⟨V, hFor, hRev, _⟩ := W.twoDirectionReducedSupportDichotomy
    (hA.symm ▸ hFourierLive 0) (hB.symm ▸ hFourierLive 1)
    (hU.symm ▸ hCoordinateLive 0) (hV.symm ▸ hCoordinateLive 1)
  have hTime := (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight
  have hFreq := (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft
  refine ⟨V, c22_rankTwenty_widthEleven_orientation_from_branches _ _ _ _ ?_ ?_⟩
  · simpa only [hA, hB, hU, hV, hTime, hFreq,
      c22RankTwentyFourierMinoritySize, c22RankTwentyCoordinateMinoritySize] using hFor
  · simpa only [hA, hB, hU, hV, hTime, hFreq,
      c22RankTwentyFourierMinoritySize, c22RankTwentyCoordinateMinoritySize] using hRev

private theorem c22_rankTwenty_mask_live_of_min_positive (G : Fin 2 → Finset (ZMod 11))
    (h : 0 < min (G 0).card (G 1).card) (s : Fin 2) : (G s).Nonempty := by
  apply Finset.card_pos.mp
  rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) s with hs | hs
  · rw [hs]
    exact lt_of_lt_of_le h (min_le_left _ _)
  · rw [hs]
    exact lt_of_lt_of_le h (min_le_right _ _)

/-- In the original actual rank-twenty width-eleven geometry, a full
selected relation supplies genuinely oriented forward and reverse
frames. Only strict ordering of the two smaller parity widths is
asserted, with the corresponding direction rigid. -/
theorem c22Actual_rankTwenty_widthEleven_exists_orientation
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank20 : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    ∃ d : FourierTag22 → ℂ,
      (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      (∀ i, d i ≠ 0 ↔ i ∈ E) ∧
      ∃ a b : ZMod 11 → C22MatchedCyclotomic11,
        ∃ (W : C22MatchedJointNormalizedCRT q a b)
          (V : C22MatchedJointNormalizedCRT q W.reverseInputPlus W.reverseInputMinus),
          W.HasOriginalTagPatterns d ∧
          C22RankTwentyWidthElevenOrientation (c22RankTwentyFourierMinoritySize E)
            (c22RankTwentyCoordinateMinoritySize E)
            (C22ReducedChannelsCoincident W.plusReduced W.minusReduced)
            (C22ReducedChannelsCoincident V.plusReduced V.minusReduced) := by
  obtain ⟨d, _, hRel, hFull⟩ :=
    c22Actual_exists_fullSupportRelation_of_properBalancedCyclicFlat q E hCyc
  have hBounds :=
    c22Actual_rankTwenty_minority_sizes_between_three_and_five q E hCyc hLeft hRight hRank20
  have hF : 0 < c22RankTwentyFourierMinoritySize E :=
    lt_of_lt_of_le (by decide : (0 : ℕ) < 3) hBounds.1.1
  have hC : 0 < c22RankTwentyCoordinateMinoritySize E :=
    lt_of_lt_of_le (by decide : (0 : ℕ) < 3) hBounds.2.1
  have hFLive := c22_rankTwenty_mask_live_of_min_positive
      (c22RankTwentySelectedFourierResidues E) hF
  have hCLive := c22_rankTwenty_mask_live_of_min_positive
      (c22RankTwentySelectedCoordinateResidues E) hC
  obtain ⟨r, hr⟩ := hFLive 0
  have hNZ : ∃ (s : Fin 2) (y : ZMod 11), d (Sum.inr (c22ActualSiteAtCRT s y)) ≠ 0 :=
    ⟨0, r, (hFull _).mpr (Finset.mem_filter.mp hr).2⟩
  obtain ⟨a, b, W, hPatterns⟩ := c22Actual_relation_exists_jointNormalizedTagFrame q d hRel hNZ
  obtain ⟨V, hOrientation⟩ := c22Actual_widthEleven_orientation_of_fullSelectedTagFrame
    q E hLeft hRight d hFull hFLive hCLive W hPatterns
  exact ⟨d, hRel, hFull, a, b, W, V, hPatterns, hOrientation⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
