module

public import Cyc22PrimeElevenInverseChannelSupport

public section

/-! The analytic inputs are named and not proved here: two per-orientation bounds, the prime
minority bound, the Paley exclusion at output minimum four, and the two separate inverse
noncoincident moment exclusions at overlaps zero and one. No residue proof, actual
tagged-relation readback, unconditional M10, or scan. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

/-- Coincident forward reduction, noncoincident inverse reduction, and
the exact numerical three-site branch of the written argument. -/
@[expose] def C22M10ThreeMomentScope (S : (ℕ × ℕ) × (ℕ × ℕ))
    (Rigid InverseRigid : Prop) : Prop :=
  Rigid ∧ ¬ InverseRigid ∧ S.1.2 = 3 ∧ S.1.1 = 10 ∧ S.2.1 = 10 ∧ S.2.2 = 5

/-- Put S=((s,r),(t,e)); w is the overlap of the two outputs of
this orientation. Rigid and InverseRigid are supplied propositions,
intended to express coincidence up to sign after joint reduction. -/
structure C22M10OrientedLiveCaseInputs (S : (ℕ × ℕ) × (ℕ × ℕ))
    (w : ℕ) (Rigid InverseRigid : Prop) : Prop where
  prime_minor_bound : 12 ≤ S.1.2 + S.2.1
  rigid_bound : Rigid → S.1.2 + 12 ≤ S.1.1 + S.2.2
  nonrigid_bound : ¬ Rigid → S.2.2 + 12 ≤ S.1.2 + S.2.1
  paley_no_output_min_four :
    Rigid → S.1.1 ≤ 10 → S.1.2 = 2 → S.2.1 = 10 → S.2.2 = 4 → False
  three_overlap_le_one : C22M10ThreeMomentScope S Rigid InverseRigid → w ≤ 1
  moments_at_overlap_zero : C22M10ThreeMomentScope S Rigid InverseRigid → w = 0 → False
  moments_at_overlap_one : C22M10ThreeMomentScope S Rigid InverseRigid → w = 1 → False

private theorem c22M10_exactly_one_rigid
    (s r t e w w' : ℕ) (Rigid InverseRigid : Prop)
    (hTimeCap : s ≤ 10) (hFrequencyCap : t ≤ 10)
    (hf : C22M10OrientedLiveCaseInputs ((s,r),(t,e)) w Rigid InverseRigid)
    (hr : C22M10OrientedLiveCaseInputs ((t,e),(s,r)) w' InverseRigid Rigid) :
    (Rigid ∧ ¬ InverseRigid) ∨ (InverseRigid ∧ ¬ Rigid) := by
  classical
  by_cases hF : Rigid
  · by_cases hR : InverseRigid
    · exact (c22PrimeEleven_both_rigid_bounds_false s r t e hTimeCap hFrequencyCap
        (hf.rigid_bound hF) (hr.rigid_bound hR)).elim
    · exact Or.inl ⟨hF,hR⟩
  · by_cases hR : InverseRigid
    · exact Or.inr ⟨hR,hF⟩
    · have hForwardNonrigid : e+12 ≤ r+t := hf.nonrigid_bound hF
      have hReverseNonrigid : r+12 ≤ e+s := hr.nonrigid_bound hR
      omega

private theorem c22M10_rigid_output_stats
    (s r t e w : ℕ) (Rigid InverseRigid : Prop)
    (hTimeCap : s ≤ 10) (hFrequencyCap : t ≤ 10) (hOutputMin : e+e ≤ t)
    (hCases : C22M10OrientedLiveCaseInputs ((s,r),(t,e)) w Rigid InverseRigid)
    (hR : Rigid) (hInv : ¬ InverseRigid) : t = 10 ∧ e = 5 := by
  have hPrime : 12 ≤ r+t := hCases.prime_minor_bound
  have hRigid : r+12 ≤ s+e := hCases.rigid_bound hR
  have hMinorCases : r=2 ∨ r=3 := by omega
  rcases hMinorCases with hTwo | hThree
  · have ht : t=10 := by omega
    have he : e=4 ∨ e=5 := by omega
    rcases he with hFour | hFive
    · exact (hCases.paley_no_output_min_four hR hTimeCap hTwo ht hFour).elim
    · exact ⟨ht,hFive⟩
  · have hs : s=10 := by omega
    have ht : t=10 := by omega
    have he : e=5 := by omega
    have hScope : C22M10ThreeMomentScope ((s,r),(t,e)) Rigid InverseRigid :=
      ⟨hR,hInv,hThree,hs,ht,he⟩
    have hOverlap := hCases.three_overlap_le_one hScope
    have hW : w=0 ∨ w=1 := by omega
    exact hW.elim (fun h => (hCases.moments_at_overlap_zero hScope h).elim)
      (fun h => (hCases.moments_at_overlap_one hScope h).elim)

/-- Nonvanishing of both inputs and their transformed sum and difference. -/
abbrev C22M10TwoChannelLive {K : Type*} [Field K] (ξ : K) (a b : ZMod 11 → K) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ fourierEval ξ (fun x => a x+b x) ≠ 0 ∧
    fourierEval ξ (fun x => a x-b x) ≠ 0

/-- Cardinality of the intersection of the two output supports. -/
@[expose] def c22M10OutputOverlap {K : Type*} [Field K] (ξ : K) (a b : ZMod 11 → K) : ℕ :=
  ((supportSites (fourierEval ξ (fun x => a x+b x))) ∩
    (supportSites (fourierEval ξ (fun x => a x-b x)))).card

private theorem c22M10_five_five_of_shore_stats {K : Type*} [Field K]
    (a b : ZMod 11 → K) (h : c22PrimeElevenShoreSupportStats a b = (10,5)) :
    (supportSites a).card = 5 ∧ (supportSites b).card = 5 := by
  have hTotal : (supportSites a).card+(supportSites b).card = 10 := congrArg Prod.fst h
  have hMin : min (supportSites a).card (supportSites b).card = 5 := congrArg Prod.snd h
  have hA := min_le_left (supportSites a).card (supportSites b).card
  have hB := min_le_right (supportSites a).card (supportSites b).card
  exact ⟨by omega,by omega⟩

/-- Once the written analytic inputs are supplied, one of the *original*
two supported shores has both physical parity slices of size five.
The assumptions provide inequalities and exclusions, not this result. -/
theorem c22PrimeEleven_either_shore_five_five_of_m10_case_inputs
    {K : Type*} [Field K] [CharZero K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K)
    (Rigid InverseRigid : Prop) (hLive : C22M10TwoChannelLive ξ a b) :
    let A := fourierEval ξ (fun x => a x+b x)
    let B := fourierEval ξ (fun x => a x-b x)
    let S := c22PrimeElevenChannelSupportStats ξ a b
    ∀ (_hTimeCap : S.1.1 ≤ 10) (_hFrequencyCap : S.2.1 ≤ 10)
      (_hForwardCases : C22M10TwoChannelLive ξ a b →
        C22M10OrientedLiveCaseInputs S (c22M10OutputOverlap ξ a b) Rigid InverseRigid)
      (_hReverseCases : IsPrimitiveRoot (ξ⁻¹) 11 → C22M10TwoChannelLive (ξ⁻¹) A B →
        C22M10OrientedLiveCaseInputs (c22PrimeElevenChannelSupportStats (ξ⁻¹) A B)
          (c22M10OutputOverlap (ξ⁻¹) A B) InverseRigid Rigid),
      ((supportSites a).card = 5 ∧ (supportSites b).card = 5) ∨
      ((supportSites A).card = 5 ∧ (supportSites B).card = 5) := by
  intro A B S hTimeCap hFrequencyCap hForwardCases hReverseCases
  have hF := hForwardCases hLive
  obtain ⟨ha,hb,hA,hB⟩ := hLive
  obtain ⟨hARev,hBRev,_,_,hRevOutA,hRevOutB⟩ :=
    c22PrimeEleven_inverseChannels_live hξ a b ha hb hA hB
  have hRev := hReverseCases hξ.inv ⟨hARev,hBRev,hRevOutA,hRevOutB⟩
  have hSwap : c22PrimeElevenChannelSupportStats (ξ⁻¹) A B = S.swap :=
    c22PrimeEleven_inverseChannels_supportStats_swap hξ a b
  let s := (supportSites a).card + (supportSites b).card
  let r := min (supportSites a).card (supportSites b).card
  let t := (supportSites A).card + (supportSites B).card
  let e := min (supportSites A).card (supportSites B).card
  have hF' : C22M10OrientedLiveCaseInputs ((s,r),(t,e))
      (c22M10OutputOverlap ξ a b) Rigid InverseRigid := hF
  have hRev' : C22M10OrientedLiveCaseInputs ((t,e),(s,r))
      (c22M10OutputOverlap (ξ⁻¹) A B) InverseRigid Rigid := by
    rw [hSwap] at hRev
    exact hRev
  have hs : s≤10 := hTimeCap
  have ht : t≤10 := hFrequencyCap
  have hrMin : r+r≤s := Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
  have heMin : e+e≤t := Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
  rcases c22M10_exactly_one_rigid s r t e _ _ Rigid InverseRigid hs ht hF' hRev' with h | h
  · obtain ⟨hTen,hFive⟩ :=
      c22M10_rigid_output_stats s r t e _ Rigid InverseRigid hs ht heMin hF' h.1 h.2
    exact Or.inr (c22M10_five_five_of_shore_stats A B (Prod.ext hTen hFive))
  · obtain ⟨hTen,hFive⟩ :=
      c22M10_rigid_output_stats t e s r _ InverseRigid Rigid ht hs hrMin hRev' h.1 h.2
    exact Or.inl (c22M10_five_five_of_shore_stats a b (Prod.ext hTen hFive))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
