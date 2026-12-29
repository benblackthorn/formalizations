module

public import Cyc22R2FourSignPaleyFrameConstruction
public import Cyc22R2PaleyFrameSupportBound

public section

/-! The two original input channels may be exchanged: the same-root plus output is unchanged and
the minus output is negated at each original key. All caps and both minima therefore keep their
meaning. No rigidity assumption is needed here, and neither r=3 field is supplied. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

private theorem c22R2_plus_support_swap {K : Type*} [Field K] (ξ : K) (a b : ZMod 11 → K) :
    c22R2PlusSupport ξ b a = c22R2PlusSupport ξ a b := by
  have h : (fun x : ZMod 11 => b x + a x) = (fun x => a x + b x) :=
    funext (fun x => add_comm (b x) (a x))
  unfold c22R2PlusSupport
  rw [h]

private theorem c22R2_minus_support_swap {K : Type*} [Field K] (ξ : K) (a b : ZMod 11 → K) :
    c22R2MinusSupport ξ b a = c22R2MinusSupport ξ a b := by
  apply Finset.ext
  intro y
  have hNeg : fourierEval ξ (fun x => b x - a x) y = -fourierEval ξ (fun x => a x - b x) y := by
    simp only [fourierEval, sub_mul, Finset.sum_sub_distrib]; ring
  change y ∈ supportSites (fourierEval ξ (fun x => b x - a x)) ↔
    y ∈ supportSites (fourierEval ξ (fun x => a x - b x))
  rw [c22R2_mem_supportSites (fourierEval ξ (fun x => b x - a x)) y,
    c22R2_mem_supportSites (fourierEval ξ (fun x => a x - b x)) y, hNeg, neg_ne_zero]

theorem c22R2_inputCap_false_of_actual_twoSite_fourSign {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K)
    (hB : (supportSites b).card = 2)
    (hTime : (supportSites a).card + (supportSites b).card ≤ 10)
    (hOutput : (c22R2PlusSupport ξ a b).card + (c22R2MinusSupport ξ a b).card ≤ 10)
    (hMin : min (c22R2PlusSupport ξ a b).card (c22R2MinusSupport ξ a b).card = 4) :
    False := by
  obtain ⟨S⟩ := c22R2_exists_actualTwoSites_of_support_card_two b hB
  obtain ⟨W⟩ := c22R2_exists_actualOutputPartition_of_twoSite_cap hξ a S hOutput
  obtain ⟨P, _, hFour, hZero⟩ := c22R2_exists_fourSign_paleyFrame_of_output_partition S W hMin
  exact c22R2_inputCap_false_of_four_sign_paleyFrame hξ P hFour hZero hTime

/-- Exact Paley field input for the stated orientation and its actual stats. -/
theorem c22M10_paley_no_output_min_four_of_actual_channels
    {K : Type*} [Field K] [CharZero K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K) (Rigid : Prop) :
    let S := c22PrimeElevenChannelSupportStats ξ a b
    Rigid → S.1.1 ≤ 10 → S.1.2 = 2 → S.2.1 = 10 → S.2.2 = 4 → False := by
  dsimp only
  intro _ hTime hMinor hOutput hSign
  change (supportSites a).card + (supportSites b).card ≤ 10 at hTime
  change min (supportSites a).card (supportSites b).card = 2 at hMinor
  change (c22R2PlusSupport ξ a b).card + (c22R2MinusSupport ξ a b).card = 10 at hOutput
  change min (c22R2PlusSupport ξ a b).card (c22R2MinusSupport ξ a b).card = 4 at hSign
  rcases le_total (supportSites a).card (supportSites b).card with hab | hba
  · have hA : (supportSites a).card = 2 := (min_eq_left hab).symm.trans hMinor
    apply c22R2_inputCap_false_of_actual_twoSite_fourSign hξ b a hA
    · simpa only [Nat.add_comm] using hTime
    · rw [c22R2_plus_support_swap ξ a b, c22R2_minus_support_swap ξ a b]
      exact hOutput.le
    · rw [c22R2_plus_support_swap ξ a b, c22R2_minus_support_swap ξ a b]
      exact hSign
  · have hB : (supportSites b).card = 2 := (min_eq_right hba).symm.trans hMinor
    exact c22R2_inputCap_false_of_actual_twoSite_fourSign hξ a b hB hTime hOutput.le hSign

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
