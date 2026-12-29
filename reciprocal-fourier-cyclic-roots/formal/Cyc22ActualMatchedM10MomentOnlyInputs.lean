module

public import Cyc22ActualMatchedM10PrimeAndOverlapFields
public import Cyc22ActualM10PaleyNoOutputMinFour
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-! Supply the exact Paley exclusion in both actual C22 orientations. No support proxy or
characteristic change. Only the r=3 moments at overlap zero or one remain premises, in each
orientation. No rank or numerical claim. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

/-- Exclusion of overlap zero and one under the oriented three-moment hypotheses. -/
structure C22M10MomentOnlyOrientedInputs (S : (ℕ × ℕ) × (ℕ × ℕ))
    (w : ℕ) (R I : Prop) : Prop where
  moments_at_overlap_zero : C22M10ThreeMomentScope S R I → w = 0 → False
  moments_at_overlap_one : C22M10ThreeMomentScope S R I → w = 1 → False

/-- Same two-orientation exceptional interface with only the moment fields. -/
@[expose] def C22ActualMatchedM10MomentOnlyCaseInputs (q : C22ProjectiveRoot) : Prop :=
  ∀ a b : ZMod 11 → C22MatchedCyclotomic11,
    let ξ := c22MatchedCyclotomic11Generator
    let A := c22M10MatchedForwardPlus a b
    let B := c22M10MatchedForwardMinus a b
    let S := c22M10MatchedForwardStats a b
    ∀ hLive : C22M10TwoChannelLive ξ a b, S.1.1 ≤ 10 → S.2.1 ≤ 10 →
      let F := c22MatchedM10RigidityFrame q a b hLive
      let R := C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced
      let I := C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced
      C22M10MomentOnlyOrientedInputs S (c22M10OutputOverlap ξ a b) R I ∧
      (IsPrimitiveRoot (ξ⁻¹) 11 → C22M10TwoChannelLive (ξ⁻¹) A B →
        C22M10MomentOnlyOrientedInputs (c22M10MatchedReverseStats a b)
          (c22M10OutputOverlap (ξ⁻¹) A B) I R)

theorem c22ActualMatchedM10ExceptionalCaseInputs_of_momentOnly (q : C22ProjectiveRoot)
    (hMoments : C22ActualMatchedM10MomentOnlyCaseInputs q) :
    C22ActualMatchedM10ExceptionalCaseInputs q := by
  have hξ : IsPrimitiveRoot c22MatchedCyclotomic11Generator 11 :=
    c22MatchedCyclotomic11Generator_isPrimitiveRoot q
  have hInv : IsPrimitiveRoot (c22MatchedCyclotomic11Generator⁻¹) 11 := hξ.inv
  unfold C22ActualMatchedM10ExceptionalCaseInputs
  unfold C22ActualMatchedM10MomentOnlyCaseInputs at hMoments
  intro a b
  dsimp only
  intro hLive hTime hFrequency
  obtain ⟨M, hReverse⟩ := hMoments a b hLive hTime hFrequency
  refine ⟨⟨c22M10_paley_no_output_min_four_of_actual_channels hξ a b _,
    M.moments_at_overlap_zero, M.moments_at_overlap_one⟩, ?_⟩
  intro _ hReverseLive
  have MRev := hReverse hInv hReverseLive
  exact ⟨c22M10_paley_no_output_min_four_of_actual_channels hInv
      (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b) _,
    MRev.moments_at_overlap_zero, MRev.moments_at_overlap_one⟩

theorem c22ActualMixedCapTenParityObstruction_of_momentOnly_matched_case_inputs
    (q : C22ProjectiveRoot) (hMoments : C22ActualMatchedM10MomentOnlyCaseInputs q) :
    C22ActualMixedCapTenParityObstruction q :=
  c22ActualMixedCapTenParityObstruction_of_exceptional_matched_case_inputs q
    (c22ActualMatchedM10ExceptionalCaseInputs_of_momentOnly q hMoments)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
