module

public import Cyc22ActualSameRootTwoDirectionDichotomy
public import Cyc22ActualMixedCapTenParityObstructionOfCaseInputs

public section

/-! The rigidity argument uses ξ in both orientations. The reverse input uses ξ⁻¹ at the
original labels. The inverse theorem exchanges the support statistics without identifying the
words pointwise. Rescaling the reverse normalization to the original A and B preserves both
integral words and hence both reduced signs. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

/-- Two support inequalities distinguished by the rigidity predicate. -/
structure C22M10RigidAlternatives (S : (ℕ × ℕ) × (ℕ × ℕ)) (Rigid : Prop) : Prop where
  rigid_bound : Rigid → S.1.2 + 12 ≤ S.1.1 + S.2.2
  nonrigid_bound : ¬ Rigid → S.2.2 + 12 ≤ S.1.2 + S.2.1

private theorem c22M10_rigidAlternatives_of_branches
    (S : (ℕ × ℕ) × (ℕ × ℕ)) (R : Prop)
    (h : (R ∧ S.1.2 + 12 ≤ S.1.1 + S.2.2) ∨
      (¬ R ∧ S.2.2 + 12 ≤ S.1.2 + S.2.1)) : C22M10RigidAlternatives S R :=
  ⟨fun hR => h.elim And.right (fun hN => (hN.1 hR).elim),
    fun hN => h.elim (fun hR => (hN hR.1).elim) And.right⟩

/-- Exactly the five fields not proved by rigid/nonrigid alternatives. -/
structure C22M10RemainingOrientedInputs (S : (ℕ × ℕ) × (ℕ × ℕ))
    (w : ℕ) (Rigid InverseRigid : Prop) : Prop where
  prime_minor_bound : 12 ≤ S.1.2 + S.2.1
  paley_no_output_min_four :
    Rigid → S.1.1 ≤ 10 → S.1.2 = 2 → S.2.1 = 10 → S.2.2 = 4 → False
  three_overlap_le_one : C22M10ThreeMomentScope S Rigid InverseRigid → w ≤ 1
  moments_at_overlap_zero : C22M10ThreeMomentScope S Rigid InverseRigid → w = 0 → False
  moments_at_overlap_one : C22M10ThreeMomentScope S Rigid InverseRigid → w = 1 → False

theorem C22M10RigidAlternatives.fill_oriented_live_inputs
    {S : (ℕ × ℕ) × (ℕ × ℕ)} {w : ℕ} {R I : Prop}
    (h : C22M10RigidAlternatives S R) (rest : C22M10RemainingOrientedInputs S w R I) :
    C22M10OrientedLiveCaseInputs S w R I :=
  ⟨rest.prime_minor_bound, h.rigid_bound, h.nonrigid_bound,
    rest.paley_no_output_min_four, rest.three_overlap_le_one,
    rest.moments_at_overlap_zero, rest.moments_at_overlap_one⟩

/-- Fourier transform of the sum with the matched field generator. -/
abbrev c22M10MatchedForwardPlus (a b : ZMod 11 → C22MatchedCyclotomic11) :=
  fourierEval c22MatchedCyclotomic11Generator (fun x => a x + b x)

/-- Fourier transform of the difference with the matched field generator. -/
abbrev c22M10MatchedForwardMinus (a b : ZMod 11 → C22MatchedCyclotomic11) :=
  fourierEval c22MatchedCyclotomic11Generator (fun x => a x - b x)

/-- Channel support statistics of the original matched signals. -/
abbrev c22M10MatchedForwardStats (a b : ZMod 11 → C22MatchedCyclotomic11) :=
  c22PrimeElevenChannelSupportStats c22MatchedCyclotomic11Generator a b

/-- Channel support statistics after the matched forward transform. -/
abbrev c22M10MatchedReverseStats (a b : ZMod 11 → C22MatchedCyclotomic11) :=
  c22PrimeElevenChannelSupportStats c22MatchedCyclotomic11Generator⁻¹
    (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b)

theorem c22M10_coefficientSupport_eq_supportSites
    {f g : ZMod 11 → C22MatchedCyclotomic11} (h : ∀ r, f r = 0 ↔ g r = 0) :
    C22MatchedJointNormalizedCRT.coefficientSupport f = supportSites g := by
  classical
  ext r
  simp only [C22MatchedJointNormalizedCRT.mem_coefficientSupport, supportSites,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (h r)

private theorem c22M10_supportSites_nonempty_of_ne
    (f : ZMod 11 → C22MatchedCyclotomic11) (hf : f ≠ 0) : (supportSites f).Nonempty := by
  classical
  by_contra h
  apply hf
  funext r
  change f r = 0
  by_contra hr
  exact h ⟨r, by
    simpa only [supportSites, Finset.mem_filter, Finset.mem_univ, true_and] using hr⟩

private theorem c22M10_reverseInputPlus_scale
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (W : C22MatchedJointNormalizedCRT q a b) (r : ZMod 11) :
    W.reverseInputPlus r = W.scale * c22M10MatchedForwardPlus a b r := by
  simp only [C22MatchedJointNormalizedCRT.reverseInputPlus, c22M10MatchedForwardPlus,
    fourierEval, W.plus_scaled, mul_assoc, Finset.mul_sum]

private theorem c22M10_reverseInputMinus_scale
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (W : C22MatchedJointNormalizedCRT q a b) (r : ZMod 11) :
    W.reverseInputMinus r = W.scale * c22M10MatchedForwardMinus a b r := by
  simp only [C22MatchedJointNormalizedCRT.reverseInputMinus, c22M10MatchedForwardMinus,
    fourierEval, W.minus_scaled, mul_assoc, Finset.mul_sum]

/-- A reverse normalization of W's two scaled outputs is one of the
original outputs as well. Only the nonzero scalar changes. -/
def c22M10RebaseReverseNormalization
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (W : C22MatchedJointNormalizedCRT q a b)
    (V : C22MatchedJointNormalizedCRT q W.reverseInputPlus W.reverseInputMinus) :
    C22MatchedJointNormalizedCRT q (c22M10MatchedForwardPlus a b)
        (c22M10MatchedForwardMinus a b) where
  scale := V.scale * W.scale
  scale_ne_zero := mul_ne_zero V.scale_ne_zero W.scale_ne_zero
  left := V.left
  right := V.right
  left_scaled r := (V.left_scaled r).trans
    ((congrArg (fun x => V.scale * x) (c22M10_reverseInputPlus_scale W r)).trans
        (mul_assoc _ _ _).symm)
  right_scaled r := (V.right_scaled r).trans
    ((congrArg (fun x => V.scale * x) (c22M10_reverseInputMinus_scale W r)).trans
        (mul_assoc _ _ _).symm)
  primitiveChannelResidue := V.primitiveChannelResidue

theorem c22M10_rebaseReverse_reducedWords
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (W : C22MatchedJointNormalizedCRT q a b)
    (V : C22MatchedJointNormalizedCRT q W.reverseInputPlus W.reverseInputMinus) :
    (c22M10RebaseReverseNormalization W V).plusReduced = V.plusReduced ∧
      (c22M10RebaseReverseNormalization W V).minusReduced = V.minusReduced :=
  ⟨rfl, rfl⟩

/-- Joint normalizations and rigidity bounds in both transform directions. -/
structure C22MatchedM10RigidityFrame (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11) where
  /-- Joint integral normalization of the original two channels. -/
  forward : C22MatchedJointNormalizedCRT q a b
  /-- Joint integral normalization of the two forward transforms. -/
  reverse : C22MatchedJointNormalizedCRT q (c22M10MatchedForwardPlus a b)
      (c22M10MatchedForwardMinus a b)
  forwardBounds : C22M10RigidAlternatives (c22M10MatchedForwardStats a b)
    (C22ReducedChannelsCoincident forward.plusReduced forward.minusReduced)
  reverseBounds : C22M10RigidAlternatives (c22M10MatchedReverseStats a b)
    (C22ReducedChannelsCoincident reverse.plusReduced reverse.minusReduced)

theorem c22MatchedM10RigidityFrame_nonempty (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11)
    (hLive : C22M10TwoChannelLive c22MatchedCyclotomic11Generator a b) :
    Nonempty (C22MatchedM10RigidityFrame q a b) := by
  obtain ⟨x, hx⟩ := c22M10_supportSites_nonempty_of_ne a hLive.1
  have hxLive : ∃ r, a r ≠ 0 ∨ b r ≠ 0 :=
    ⟨x, Or.inl (by
      simpa only [supportSites, Finset.mem_filter, Finset.mem_univ, true_and] using hx)⟩
  obtain ⟨W⟩ := c22_exists_matchedJointNormalizedCRT q a b hxLive
  obtain ⟨hZA, hZB, _, _, hZU, hZV⟩ := W.exact_field_zero_patterns
  have hA : W.leftSupport = supportSites a := c22M10_coefficientSupport_eq_supportSites hZA
  have hB : W.rightSupport = supportSites b := c22M10_coefficientSupport_eq_supportSites hZB
  have hU : W.plusFrequencySupport = supportSites (c22M10MatchedForwardPlus a b) :=
    c22M10_coefficientSupport_eq_supportSites hZU
  have hV : W.minusFrequencySupport = supportSites (c22M10MatchedForwardMinus a b) :=
    c22M10_coefficientSupport_eq_supportSites hZV
  have hAN : W.leftSupport.Nonempty := hA.symm ▸ c22M10_supportSites_nonempty_of_ne a hLive.1
  have hBN : W.rightSupport.Nonempty := hB.symm ▸ c22M10_supportSites_nonempty_of_ne b hLive.2.1
  have hUN : W.plusFrequencySupport.Nonempty := hU.symm ▸
    c22M10_supportSites_nonempty_of_ne (c22M10MatchedForwardPlus a b) hLive.2.2.1
  have hVN : W.minusFrequencySupport.Nonempty := hV.symm ▸
    c22M10_supportSites_nonempty_of_ne (c22M10MatchedForwardMinus a b) hLive.2.2.2
  obtain ⟨V, hForward, hReverse, _⟩ := W.twoDirectionReducedSupportDichotomy hAN hBN hUN hVN
  simp only [hA, hB, hU, hV] at hForward hReverse
  let V' := c22M10RebaseReverseNormalization W V
  have hSwap : c22M10MatchedReverseStats a b = (c22M10MatchedForwardStats a b).swap :=
    c22PrimeEleven_inverseChannels_supportStats_swap
      (c22MatchedCyclotomic11Generator_isPrimitiveRoot q) a b
  have hForwardFields : C22M10RigidAlternatives (c22M10MatchedForwardStats a b)
      (C22ReducedChannelsCoincident W.plusReduced W.minusReduced) :=
    c22M10_rigidAlternatives_of_branches _ _ hForward
  have hReverseFields : C22M10RigidAlternatives (c22M10MatchedForwardStats a b).swap
      (C22ReducedChannelsCoincident V.plusReduced V.minusReduced) :=
    c22M10_rigidAlternatives_of_branches _ _ hReverse
  refine ⟨⟨W, V', hForwardFields, ?_⟩⟩
  obtain ⟨hPlusReduced, hMinusReduced⟩ := c22M10_rebaseReverse_reducedWords W V
  change C22M10RigidAlternatives (c22M10MatchedReverseStats a b)
    (C22ReducedChannelsCoincident (c22M10RebaseReverseNormalization W V).plusReduced
      (c22M10RebaseReverseNormalization W V).minusReduced)
  rw [hSwap, hPlusReduced, hMinusReduced]
  exact hReverseFields

/-- Chosen forward and reverse rigidity data for a live signal pair. -/
@[expose] def c22MatchedM10RigidityFrame (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11)
    (hLive : C22M10TwoChannelLive c22MatchedCyclotomic11Generator a b) :
    C22MatchedM10RigidityFrame q a b :=
  Classical.choice (c22MatchedM10RigidityFrame_nonempty q a b hLive)

/-- The remaining assumptions refer to the chosen integral words on each direction, not
arbitrary rigid propositions. The overlap in each orientation uses its own root. -/
@[expose] def C22ActualMatchedM10RemainingCaseInputs (q : C22ProjectiveRoot) : Prop :=
  ∀ a b : ZMod 11 → C22MatchedCyclotomic11,
    let ξ := c22MatchedCyclotomic11Generator
    let A := c22M10MatchedForwardPlus a b
    let B := c22M10MatchedForwardMinus a b
    let S := c22M10MatchedForwardStats a b
    ∀ hLive : C22M10TwoChannelLive ξ a b, S.1.1 ≤ 10 → S.2.1 ≤ 10 →
      let F := c22MatchedM10RigidityFrame q a b hLive
      let R := C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced
      let I := C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced
      C22M10RemainingOrientedInputs S (c22M10OutputOverlap ξ a b) R I ∧
      (IsPrimitiveRoot (ξ⁻¹) 11 → C22M10TwoChannelLive (ξ⁻¹) A B →
        C22M10RemainingOrientedInputs (c22M10MatchedReverseStats a b)
          (c22M10OutputOverlap (ξ⁻¹) A B) I R)

theorem c22ActualMatchedM10CaseInputs_of_remaining
    (q : C22ProjectiveRoot) (hRest : C22ActualMatchedM10RemainingCaseInputs q) :
    C22ActualMatchedM10CaseInputs := by
  unfold C22ActualMatchedM10CaseInputs
  unfold C22ActualMatchedM10RemainingCaseInputs at hRest
  intro a b
  dsimp only
  intro hLive hTime hFrequency
  let F := c22MatchedM10RigidityFrame q a b hLive
  let R := C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced
  let I := C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced
  obtain ⟨hF, hR⟩ := hRest a b hLive hTime hFrequency
  refine ⟨R, I, F.forwardBounds.fill_oriented_live_inputs hF, ?_⟩
  intro hPrimitiveRev hLiveRev
  exact F.reverseBounds.fill_oriented_live_inputs (hR hPrimitiveRev hLiveRev)

theorem c22ActualMixedCapTenParityObstruction_of_remaining_matched_case_inputs
    (q : C22ProjectiveRoot) (hRest : C22ActualMatchedM10RemainingCaseInputs q) :
    C22ActualMixedCapTenParityObstruction q :=
  c22ActualMixedCapTenParityObstruction_of_matched_case_inputs q
    (c22ActualMatchedM10CaseInputs_of_remaining q hRest)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
