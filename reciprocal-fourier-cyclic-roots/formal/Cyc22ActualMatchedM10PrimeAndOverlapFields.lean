module

import Cyc22R3ReducedReverseOverlapGeometry
import Cyc22R2ActualOutputPartition
public import Cyc22ActualMatchedM10RigidFields
public import Cyc22R3ActualPrimeSupportOverlap

public section

/-! Prime support bounds in both orientations. Apply the prime uncertainty theorem over the same
characteristic-zero field, first at ξ and then at ξ⁻¹. The parity identities at each site keep
each support inside the output union. Overlap counts the intersection of the two original masks
for that orientation. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton
  (fourierEval supportSites prime_fourier_support_bound)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem c22M10_prime_word_has_nonzero_site {K : Type*} [Field K]
    (w : ZMod 11 → K) (hw : w ≠ 0) : ∃ x, w x ≠ 0 := by
  classical
  by_contra hn
  apply hw
  funext x
  change w x = 0
  by_contra hx
  exact hn ⟨x, hx⟩

private theorem c22M10_matched_coefficientSupport_eq_prime_support
    (w : ZMod 11 → C22MatchedCyclotomic11) :
    C22MatchedJointNormalizedCRT.coefficientSupport w = supportSites w := by
  ext x
  rw [C22MatchedJointNormalizedCRT.mem_coefficientSupport, c22R2_mem_supportSites]

private theorem c22M10_matched_positive_floor (q : C22ProjectiveRoot)
    (w : ZMod 11 → C22MatchedCyclotomic11) (hw : w ≠ 0) :
    12 ≤ (supportSites w).card +
      (supportSites (fourierEval c22MatchedCyclotomic11Generator w)).card := by
  obtain ⟨r, hr⟩ := c22M10_prime_word_has_nonzero_site w hw
  have h := C22MatchedJointNormalizedCRT.matchedPrimeFourier_support_floor q w
    ⟨r, (C22MatchedJointNormalizedCRT.mem_coefficientSupport w r).2 hr⟩
  simpa only [c22M10_matched_coefficientSupport_eq_prime_support] using h

private theorem c22M10_prime_floor_at_primitive {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (w : ZMod 11 → K) (hw : w ≠ 0) :
    12 ≤ (supportSites w).card + (supportSites (fourierEval ξ w)).card :=
  prime_fourier_support_bound hξ w (c22M10_prime_word_has_nonzero_site w hw)

/-- The individual parity transforms are supported in the true union
of the signed channel transforms. This holds in either orientation
without relabeling the original parity or Fourier argument. -/
theorem c22M10_prime_input_supports_subset_outputs {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K) :
    let A := fourierEval ξ (fun x => a x + b x)
    let B := fourierEval ξ (fun x => a x - b x)
    supportSites (fourierEval ξ a) ⊆ supportSites A ∪ supportSites B ∧
      supportSites (fourierEval ξ b) ⊆ supportSites A ∪ supportSites B := by
  intro A B
  classical
  have hZero (r : ZMod 11) (hr : r ∉ supportSites A ∪ supportSites B) :
      fourierEval ξ a r = 0 ∧ fourierEval ξ b r = 0 := by
    have hA : A r = 0 := by
      by_contra hh
      exact hr (Finset.mem_union.mpr (Or.inl ((c22R2_mem_supportSites A r).2 hh)))
    have hB : B r = 0 := by
      by_contra hh
      exact hr (Finset.mem_union.mpr (Or.inr ((c22R2_mem_supportSites B r).2 hh)))
    have hSite := c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b r
    have hs : A r + B r = 0 := by rw [hA, hB, add_zero]
    have hd : A r - B r = 0 := by rw [hA, hB, sub_zero]
    exact ⟨hSite.1.mp hs, hSite.2.1.mp hd⟩
  constructor
  · intro r hr
    by_contra h
    exact (c22R2_mem_supportSites (fourierEval ξ a) r).1 hr (hZero r h).1
  · intro r hr
    by_contra h
    exact (c22R2_mem_supportSites (fourierEval ξ b) r).1 hr (hZero r h).2

/-- Prime minor bound and overlap bound in the three-moment range. -/
structure C22M10PrimeSupportFields (S : (ℕ × ℕ) × (ℕ × ℕ)) (w : ℕ) : Prop where
  prime_minor_bound : 12 ≤ S.1.2 + S.2.1
  three_overlap_le_one : ∀ R I : Prop, C22M10ThreeMomentScope S R I → w ≤ 1

/-- Literal smaller input selector and the exact 9225 overlap receiver.
No assumption about reduced supports, major/minor orientation labels
or the individual nonvanishing of reduced words is used. -/
theorem c22M10_primeSupportFields_of_two_floors {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K)
    (ha : 12 ≤ (supportSites a).card + (supportSites (fourierEval ξ a)).card)
    (hb : 12 ≤ (supportSites b).card + (supportSites (fourierEval ξ b)).card) :
    C22M10PrimeSupportFields (c22PrimeElevenChannelSupportStats ξ a b)
        (c22M10OutputOverlap ξ a b) := by
  let C := supportSites (fourierEval ξ (fun x => a x + b x))
  let D := supportSites (fourierEval ξ (fun x => a x - b x))
  let r := min (supportSites a).card (supportSites b).card
  obtain ⟨hA, hB⟩ := c22M10_prime_input_supports_subset_outputs hξ a b
  have hSmall : ∃ H : Finset (ZMod 11), H ⊆ C ∪ D ∧ 12 ≤ r + H.card := by
    rcases le_total (supportSites a).card (supportSites b).card with h | h
    · exact ⟨supportSites (fourierEval ξ a), hA, by simpa only [r, min_eq_left h] using ha⟩
    · exact ⟨supportSites (fourierEval ξ b), hB, by simpa only [r, min_eq_right h] using hb⟩
  obtain ⟨H, hH, hFloor⟩ := hSmall
  constructor
  · change 12 ≤ r + (C.card + D.card)
    exact hFloor.trans (Nat.add_le_add_left
      ((Finset.card_le_card hH).trans (Finset.card_union_le C D)) r)
  · intro R I hScope
    have hThree : r = 3 := hScope.2.2.1
    have hTotal : C.card + D.card = 10 := hScope.2.2.2.2.1
    have hMin : min C.card D.card = 5 := hScope.2.2.2.2.2
    have hC := min_le_left C.card D.card
    have hD := min_le_right C.card D.card
    change (C ∩ D).card ≤ 1
    exact c22_r3_overlap_le_one_of_three_site_prime_support_floor C D H
      (by omega) (by omega) hH (by simpa only [hThree] using hFloor)

theorem c22ActualMatchedM10_forwardPrimeSupportFields (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11)
    (hLive : C22M10TwoChannelLive c22MatchedCyclotomic11Generator a b) :
    C22M10PrimeSupportFields (c22M10MatchedForwardStats a b)
      (c22M10OutputOverlap c22MatchedCyclotomic11Generator a b) :=
  c22M10_primeSupportFields_of_two_floors (c22MatchedCyclotomic11Generator_isPrimitiveRoot q) a b
    (c22M10_matched_positive_floor q a hLive.1) (c22M10_matched_positive_floor q b hLive.2.1)

/-- The inverse-root support floor uses the exact given inverse root
in the same matched field, and its output overlap uses original sites. -/
theorem c22ActualMatchedM10_reversePrimeSupportFields
    (a b : ZMod 11 → C22MatchedCyclotomic11)
    (hInv : IsPrimitiveRoot (c22MatchedCyclotomic11Generator⁻¹) 11)
    (hLive : C22M10TwoChannelLive c22MatchedCyclotomic11Generator⁻¹
      (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b)) :
    C22M10PrimeSupportFields (c22M10MatchedReverseStats a b)
      (c22M10OutputOverlap c22MatchedCyclotomic11Generator⁻¹
        (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b)) :=
  c22M10_primeSupportFields_of_two_floors hInv
    (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b)
    (c22M10_prime_floor_at_primitive hInv _ hLive.1)
    (c22M10_prime_floor_at_primitive hInv _ hLive.2.1)

/-- The three remaining exceptional checks, with no numerical or
support substitution for any of them. -/
structure C22M10ExceptionalOrientedInputs (S : (ℕ × ℕ) × (ℕ × ℕ))
    (w : ℕ) (R I : Prop) : Prop where
  paley_no_output_min_four :
    R → S.1.1 ≤ 10 → S.1.2 = 2 → S.2.1 = 10 → S.2.2 = 4 → False
  moments_at_overlap_zero : C22M10ThreeMomentScope S R I → w = 0 → False
  moments_at_overlap_one : C22M10ThreeMomentScope S R I → w = 1 → False

theorem C22M10PrimeSupportFields.fill_remaining_oriented_inputs
    {S : (ℕ × ℕ) × (ℕ × ℕ)} {w : ℕ} {R I : Prop}
    (h : C22M10PrimeSupportFields S w) (E : C22M10ExceptionalOrientedInputs S w R I) :
    C22M10RemainingOrientedInputs S w R I :=
  ⟨h.prime_minor_bound, E.paley_no_output_min_four, h.three_overlap_le_one R I,
    E.moments_at_overlap_zero, E.moments_at_overlap_one⟩

/-- Exceptional-case requirements for live matched signals under both support caps. -/
@[expose] def C22ActualMatchedM10ExceptionalCaseInputs (q : C22ProjectiveRoot) : Prop :=
  ∀ a b : ZMod 11 → C22MatchedCyclotomic11,
    let ξ := c22MatchedCyclotomic11Generator
    let A := c22M10MatchedForwardPlus a b
    let B := c22M10MatchedForwardMinus a b
    let S := c22M10MatchedForwardStats a b
    ∀ hLive : C22M10TwoChannelLive ξ a b, S.1.1 ≤ 10 → S.2.1 ≤ 10 →
      let F := c22MatchedM10RigidityFrame q a b hLive
      let R := C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced
      let I := C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced
      C22M10ExceptionalOrientedInputs S (c22M10OutputOverlap ξ a b) R I ∧
      (IsPrimitiveRoot (ξ⁻¹) 11 → C22M10TwoChannelLive (ξ⁻¹) A B →
        C22M10ExceptionalOrientedInputs (c22M10MatchedReverseStats a b)
          (c22M10OutputOverlap (ξ⁻¹) A B) I R)

theorem c22ActualMatchedM10RemainingCaseInputs_of_exceptional (q : C22ProjectiveRoot)
    (hE : C22ActualMatchedM10ExceptionalCaseInputs q) :
        C22ActualMatchedM10RemainingCaseInputs q := by
  unfold C22ActualMatchedM10RemainingCaseInputs
  unfold C22ActualMatchedM10ExceptionalCaseInputs at hE
  intro a b
  dsimp only
  intro hLive hTime hFrequency
  obtain ⟨hF, hR⟩ := hE a b hLive hTime hFrequency
  refine ⟨(c22ActualMatchedM10_forwardPrimeSupportFields
      q a b hLive).fill_remaining_oriented_inputs hF,
    fun hInv hRevLive => ?_⟩
  exact (c22ActualMatchedM10_reversePrimeSupportFields
      a b hInv hRevLive).fill_remaining_oriented_inputs
    (hR hInv hRevLive)

theorem c22ActualMixedCapTenParityObstruction_of_exceptional_matched_case_inputs
    (q : C22ProjectiveRoot) (hE : C22ActualMatchedM10ExceptionalCaseInputs q) :
    C22ActualMixedCapTenParityObstruction q :=
  c22ActualMixedCapTenParityObstruction_of_remaining_matched_case_inputs q
    (c22ActualMatchedM10RemainingCaseInputs_of_exceptional q hE)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
