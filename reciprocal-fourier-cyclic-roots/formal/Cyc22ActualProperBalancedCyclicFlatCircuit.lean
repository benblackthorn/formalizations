module

public import Cyc22ActualCyclicFlatCircuitsOfRankTwentyExclusion
public import Cyc22ActualRankTwentyThreeFiveOneOverlapReduction
public import Cyc22ActualRankTwentyW1Frame
public import Cyc22ActualRankTwentyW1DisjointComplexRectangle
public import Cyc22RankTwentyW1PoweredIntegralRoot
public import Cyc22RankTwentyW1TwoMaskRectangleExclusion

public section

/-! Close the actual rank-twenty exception on the original C22 labels, then apply the existing
circuit receiver. The oriented reduction may exchange the shores, not the physical q. The only
root passed to the rectangle exhaustion is the power for that same frame's absent/shared
frequency chart. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- No literal proper balanced cyclic flat at width eleven has rank twenty. -/
theorem c22Actual_midpointRankTwentyExclusion (q : C22ProjectiveRoot) :
    C22ActualMidpointRankTwentyExclusion q := by
  intro E hCyc hLeft hRight hRank
  obtain ⟨F,_hShore,hCycF,hLeftF,hRightF,hRankF,hThree,hFive,hOverlap⟩ :=
    c22Actual_rankTwenty_exists_threeFive_overlap_one q E hCyc hLeft hRight hRank
  have hFrameOverlap : (c22RankTwentyOutputKeyMask F 0 ∩
      c22RankTwentyOutputKeyMask F 1).card = 1 := hOverlap
  obtain ⟨W⟩ :=
    c22Actual_rankTwenty_w1_frame q F hLeftF hRightF hRankF hThree hFive hFrameOverlap
  let d := W.S.shared-W.S.absent
  have hd : d ≠ 0 := sub_ne_zero.mpr W.S.shared_ne_absent
  let ζ := c22ActualCRTPrimeRoot q ^ d.val
  have hζ : IsPrimitiveRoot ζ 11 := c22_rankTwenty_w1_power_actual_isPrimitiveRoot q d hd
  have hRectangle : Disjoint W.C W.B ∧ C22RankTwentyW1AdditiveRectangle ζ W.T W.C W.B :=
    c22Actual_rankTwenty_w1_disjoint_complex_rectangle
      q F hCycF hLeftF hRightF hRankF W.aTag W.bTag W.tag_ne W.B_card W.S W.t
  have hT : W.T = c22RankTwentyW1CanonicalMinority ∨ W.T = {3,7,8,9} := by
    rcases W.T_candidates with h | h
    · exact Or.inr h
    · exact Or.inl h
  exact c22RankTwentyW1_no_three_by_three_additive_rectangle
    ζ hζ W.T W.C W.B hT W.C_card W.B_card hRectangle.1 hRectangle.2

/-- Every actual proper balanced cyclic flat has eleven original labels
on each shore, rank twenty-one, and every proper subset is independent. -/
theorem c22Actual_properBalancedCyclicFlat_circuit
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E) :
    E.toLeft.card = 11 ∧ E.toRight.card = 11 ∧
      (c22PhysicalProjectiveDecone q).centralRank E = 21 ∧
      (c22PhysicalProjectiveDecone q).centralRank E < E.card ∧
      ∀ F : Finset FourierTag22, F ⊆ E → F ≠ E →
        (c22PhysicalProjectiveDecone q).centralRank F = F.card :=
  c22Actual_properBalancedCyclicFlat_circuit_of_midpointRankTwentyExclusion
    q E hCyc (c22Actual_midpointRankTwentyExclusion q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
