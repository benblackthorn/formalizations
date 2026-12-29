module

public import Cyc22M10ConditionalFiveFiveReceiver
public import Cyc22R2ActualFiveSignSupportSeven

public section

/-! The stronger cap-ten arithmetic receiver: both literal shore totals cannot be ten when both
channels are live, with the same two actual directional case records as the previous five/five
receiver. The two rigidity alternatives are compared after the exact inverse support-stat swap.
Two nonrigid bounds are incompatible too, including the r=e=5 candidate. In the rigid
orientation r=2 or 3. The existing r=3 fields exclude both overlaps and the Paley-four field
excludes e=4 for r=2. The exact five-sign result forces 7+2, not 10. No cyclic-flat or
width-at-most-nine result is imported or assumed. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

private theorem c22M10_fiveSign_outputSets_swap {K : Type*} [Field K]
    (xi : K) (a b : ZMod 11 → K) :
    c22R2PlusSupport xi b a = c22R2PlusSupport xi a b ∧
      c22R2MinusSupport xi b a = c22R2MinusSupport xi a b := by
  constructor
  · have h : (fun x : ZMod 11 => b x+a x) = (fun x => a x+b x) :=
      funext (fun x => add_comm (b x) (a x))
    unfold c22R2PlusSupport
    rw [h]
  · apply Finset.ext
    intro y
    have hNeg : fourierEval xi (fun x => b x-a x) y = -fourierEval xi (fun x => a x-b x) y := by
      simp only [fourierEval,sub_mul,Finset.sum_sub_distrib]; ring
    change y ∈ supportSites (fourierEval xi (fun x => b x-a x)) ↔
      y ∈ supportSites (fourierEval xi (fun x => a x-b x))
    rw [c22R2_mem_supportSites (fourierEval xi (fun x => b x-a x)) y,
      c22R2_mem_supportSites (fourierEval xi (fun x => a x-b x)) y,hNeg,neg_ne_zero]

theorem c22M10_fiveSign_inputTotal_eq_nine {K : Type*} [Field K] [CharZero K]
    {xi : K} (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K)
    (hTime : (c22PrimeElevenChannelSupportStats xi a b).1.1 ≤ 10)
    (hMinor : (c22PrimeElevenChannelSupportStats xi a b).1.2 = 2)
    (hOutput : (c22PrimeElevenChannelSupportStats xi a b).2.1 ≤ 10)
    (hFive : (c22PrimeElevenChannelSupportStats xi a b).2.2 = 5) :
    (c22PrimeElevenChannelSupportStats xi a b).1.1 = 9 := by
  change (supportSites a).card + (supportSites b).card ≤ 10 at hTime
  change min (supportSites a).card (supportSites b).card = 2 at hMinor
  change (c22R2PlusSupport xi a b).card + (c22R2MinusSupport xi a b).card ≤ 10 at hOutput
  change min (c22R2PlusSupport xi a b).card (c22R2MinusSupport xi a b).card = 5 at hFive
  change (supportSites a).card + (supportSites b).card = 9
  rcases le_total (supportSites a).card (supportSites b).card with hab | hba
  · have hA : (supportSites a).card = 2 := (min_eq_left hab).symm.trans hMinor
    obtain ⟨hPlus,hMinus⟩ := c22M10_fiveSign_outputSets_swap xi a b
    have hSeven := c22R2_actual_twoSite_fiveSign_large_support_eq_seven hxi b a hA
      (by simpa only [Nat.add_comm] using hTime)
      (by rw [hPlus,hMinus]; exact hOutput)
      (by rw [hPlus,hMinus]; exact hFive)
    omega
  · have hB : (supportSites b).card = 2 := (min_eq_right hba).symm.trans hMinor
    have hSeven := c22R2_actual_twoSite_fiveSign_large_support_eq_seven
      hxi a b hB hTime hOutput hFive
    omega

private theorem c22M10_two_fullTotals_false_in_rigid_orientation
    {K : Type*} [Field K] [CharZero K] {xi : K}
    (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K) (Rigid InverseRigid : Prop)
    (hTime : (c22PrimeElevenChannelSupportStats xi a b).1.1 = 10)
    (hOutput : (c22PrimeElevenChannelSupportStats xi a b).2.1 = 10)
    (hCases : C22M10OrientedLiveCaseInputs (c22PrimeElevenChannelSupportStats xi a b)
      (c22M10OutputOverlap xi a b) Rigid InverseRigid)
    (hRigid : Rigid) (hOther : ¬ InverseRigid) : False := by
  let S := c22PrimeElevenChannelSupportStats xi a b
  have hs : S.1.1 = 10 := hTime
  have ht : S.2.1 = 10 := hOutput
  have hPrime : 12 ≤ S.1.2 + S.2.1 := hCases.prime_minor_bound
  have hBound : S.1.2 + 12 ≤ S.1.1 + S.2.2 := hCases.rigid_bound hRigid
  let C := (c22R2PlusSupport xi a b).card
  let D := (c22R2MinusSupport xi a b).card
  have hMin : S.2.2 + S.2.2 ≤ S.2.1 := by
    change min C D + min C D ≤ C+D
    exact Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
  have hR : S.1.2 = 2 ∨ S.1.2 = 3 := by omega
  rcases hR with hTwo | hThree
  · have hE : S.2.2 = 4 ∨ S.2.2 = 5 := by omega
    rcases hE with hFour | hFive
    · exact hCases.paley_no_output_min_four hRigid hs.le hTwo ht hFour
    · have hNine : S.1.1 = 9 := c22M10_fiveSign_inputTotal_eq_nine hxi a b hs.le hTwo ht.le hFive
      omega
  · have hFive : S.2.2 = 5 := by omega
    have hScope : C22M10ThreeMomentScope S Rigid InverseRigid :=
      ⟨hRigid,hOther,hThree,hs,ht,hFive⟩
    have hOverlap := hCases.three_overlap_le_one hScope
    have hW : c22M10OutputOverlap xi a b = 0 ∨ c22M10OutputOverlap xi a b = 1 := by omega
    exact hW.elim (hCases.moments_at_overlap_zero hScope)
      (hCases.moments_at_overlap_one hScope)

/-- Same literal support conventions in both directions. The inverse
root and inverse words are supplied by the existing exact inverse
receiver, not independently relabeled or changed. -/
theorem c22PrimeEleven_no_both_totals_ten_of_m10_case_inputs
    {K : Type*} [Field K] [CharZero K] {xi : K}
    (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K)
    (Rigid InverseRigid : Prop) (hLive : C22M10TwoChannelLive xi a b) :
    let A := fourierEval xi (fun x => a x+b x)
    let B := fourierEval xi (fun x => a x-b x)
    let S := c22PrimeElevenChannelSupportStats xi a b
    ∀ (_hTime : S.1.1 = 10) (_hFrequency : S.2.1 = 10)
      (_hForward : C22M10OrientedLiveCaseInputs S (c22M10OutputOverlap xi a b) Rigid InverseRigid)
      (_hReverse : IsPrimitiveRoot (xi⁻¹) 11 → C22M10TwoChannelLive (xi⁻¹) A B →
        C22M10OrientedLiveCaseInputs (c22PrimeElevenChannelSupportStats (xi⁻¹) A B)
          (c22M10OutputOverlap (xi⁻¹) A B) InverseRigid Rigid), False := by
  classical
  intro A B S hTime hFrequency hForward hReverse
  obtain ⟨ha,hb,hA,hB⟩ := hLive
  obtain ⟨hRevA,hRevB,_,_,hRevOutA,hRevOutB⟩ :=
    c22PrimeEleven_inverseChannels_live hxi a b ha hb hA hB
  let T := c22PrimeElevenChannelSupportStats (xi⁻¹) A B
  have hR : C22M10OrientedLiveCaseInputs T
      (c22M10OutputOverlap (xi⁻¹) A B) InverseRigid Rigid :=
    hReverse hxi.inv ⟨hRevA,hRevB,hRevOutA,hRevOutB⟩
  have hSwap : T = S.swap := c22PrimeEleven_inverseChannels_supportStats_swap hxi a b
  have hRevTime : T.1.1 = 10 := by rw [hSwap]; exact hFrequency
  have hRevFreq : T.2.1 = 10 := by rw [hSwap]; exact hTime
  by_cases hRigid : Rigid
  · have hInv : ¬ InverseRigid := by
      intro h
      have hSecond : T.1.2+12 ≤ T.1.1+T.2.2 := hR.rigid_bound h
      rw [hSwap] at hSecond
      change S.2.2+12 ≤ S.2.1+S.1.2 at hSecond
      exact c22PrimeEleven_both_rigid_bounds_false S.1.1 S.1.2 S.2.1 S.2.2
        hTime.le hFrequency.le (hForward.rigid_bound hRigid) hSecond
    exact c22M10_two_fullTotals_false_in_rigid_orientation
      hxi a b Rigid InverseRigid hTime hFrequency hForward hRigid hInv
  · have hInv : InverseRigid := by
      by_contra h
      have hFirst : S.2.2+12 ≤ S.1.2+S.2.1 := hForward.nonrigid_bound hRigid
      have hSecond : T.2.2+12 ≤ T.1.2+T.2.1 := hR.nonrigid_bound h
      rw [hSwap] at hSecond
      change S.1.2+12 ≤ S.2.2+S.1.1 at hSecond
      omega
    exact c22M10_two_fullTotals_false_in_rigid_orientation
      hxi.inv A B InverseRigid Rigid hRevTime hRevFreq hR hInv hRigid

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
