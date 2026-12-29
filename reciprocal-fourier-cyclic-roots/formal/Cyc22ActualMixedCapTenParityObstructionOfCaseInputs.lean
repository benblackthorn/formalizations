module

import Cyc22R2ActualOutputPartition
public import Cyc22ActualMidpointConditionalMixedCapTen
public import Cyc22ActualMatchedCyclotomic11SupportDescent
public import Cyc22M10ConditionalFiveFiveReceiver

public section

/-! They are supplied for the descended words, not assumed conclusions about the original tagged
support. No proof of these analytic inputs, cut selection, rank claim, data, or replay. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

attribute [local instance] c22MatchedCyclotomic11Field

private theorem c22M10_matchedCyclotomic11_charZero (q : C22ProjectiveRoot) :
    CharZero C22MatchedCyclotomic11 := by
  constructor
  intro m n h
  have hC : (m : ℂ) = (n : ℂ) := by
    simpa only [map_natCast] using congrArg (c22MatchedCyclotomic11Embedding q) h
  exact CharZero.cast_injective hC

/-- Named input package at the concrete rational cyclotomic generator.
Its universal word quantifier is outside the live/cap hypotheses:
one may invoke it on the pair selected by exact-support descent. -/
@[expose] def C22ActualMatchedM10CaseInputs : Prop :=
  ∀ a b : ZMod 11 → C22MatchedCyclotomic11,
    let ξ := c22MatchedCyclotomic11Generator
    let A := fourierEval ξ (fun x => a x+b x)
    let B := fourierEval ξ (fun x => a x-b x)
    let S := c22PrimeElevenChannelSupportStats ξ a b
    C22M10TwoChannelLive ξ a b → S.1.1 ≤ 10 → S.2.1 ≤ 10 →
    ∃ Rigid InverseRigid : Prop,
      C22M10OrientedLiveCaseInputs S (c22M10OutputOverlap ξ a b) Rigid InverseRigid ∧
      (IsPrimitiveRoot (ξ⁻¹) 11 → C22M10TwoChannelLive (ξ⁻¹) A B →
        C22M10OrientedLiveCaseInputs (c22PrimeElevenChannelSupportStats (ξ⁻¹) A B)
          (c22M10OutputOverlap (ξ⁻¹) A B) InverseRigid Rigid)

private theorem c22M10_descended_site_support_card {K : Type*} [Field K]
    (f : ZMod 11 → K) (w : Fin 22 → ℂ) (s : Fin 2)
    (hZero : ∀ r, f r = 0 ↔ w (c22ActualSiteAtCRT s r) = 0) :
    (supportSites f).card =
      (c22ActualLiteralParitySlice (c22ActualWordSupport w) s).card := by
  classical
  have hSupport : supportSites f = supportSites (c22ActualCRTParityWord w s) := by
    ext r
    exact (c22R2_mem_supportSites f r).trans ((not_congr (hZero r)).trans
      (c22R2_mem_supportSites (c22ActualCRTParityWord w s) r).symm)
  rw [hSupport,c22Actual_crtParitySupport_card]

private theorem c22M10_actual_word_parities_sum (w : Fin 22 → ℂ) :
    (c22ActualLiteralParitySlice (c22ActualWordSupport w) 0).card +
      (c22ActualLiteralParitySlice (c22ActualWordSupport w) 1).card =
      (c22ActualWordSupport w).card := by
  rw [← c22Actual_crtParitySupport_card w 0,← c22Actual_crtParitySupport_card w 1]
  exact (c22Actual_wordSupport_card_eq_crtParityCards w).symm

private theorem c22M10_descended_live_of_owned_site {K : Type*} [Field K]
    (f : ZMod 11 → K) (w : Fin 22 → ℂ) (s : Fin 2)
    (hCard : (supportSites f).card =
      (c22ActualLiteralParitySlice (c22ActualWordSupport w) s).card)
    (hLive : ∃ a : Fin 22, a.val % 2 = s.val ∧ w a ≠ 0) : f ≠ 0 := by
  classical
  have hPos : 0 < (supportSites f).card := by
    rw [hCard]
    obtain ⟨a,hParity,ha⟩ := hLive
    exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr
      ⟨by simpa only [c22ActualWordSupport,Finset.mem_filter,Finset.mem_univ,true_and] using ha,
        hParity⟩⟩
  intro hZero
  have hEmpty : supportSites f = ∅ := by
    rw [hZero]
    ext r
    simp [supportSites]
  have hBad : 0 < 0 := by
    simpa only [hEmpty,Finset.card_empty] using hPos
  exact (Nat.lt_irrefl 0) hBad

private theorem c22M10_all_literal_parity_at_least_five
    (S : Finset (Fin 22))
    (h0 : (c22ActualLiteralParitySlice S 0).card = 5)
    (h1 : (c22ActualLiteralParitySlice S 1).card = 5) :
    ∀ s : Fin 2, 5 ≤ (c22ActualLiteralParitySlice S s).card := by
  intro s
  rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) s with rfl | rfl
  · exact h0.ge
  · exact h1.ge

theorem c22ActualMixedCapTenParityObstruction_of_matched_case_inputs
    (q : C22ProjectiveRoot) (hInputs : C22ActualMatchedM10CaseInputs) :
    C22ActualMixedCapTenParityObstruction q := by
  classical
  let : CharZero C22MatchedCyclotomic11 := c22M10_matchedCyclotomic11_charZero q
  unfold C22ActualMixedCapTenParityObstruction
  intro d _hNonzero hRel hCoordinateCap hFourierCap hBoth
  obtain ⟨a,b,hPattern⟩ :=
    c22Actual_relation_crtExactFourZeroPatterns_over_matchedCyclotomic11 q d hRel
  let ξ := c22MatchedCyclotomic11Generator
  let A := fourierEval ξ (fun x => a x+b x)
  let B := fourierEval ξ (fun x => a x-b x)
  let wF : Fin 22 → ℂ := fun j => d (Sum.inr j)
  let wC : Fin 22 → ℂ := fun i => d (Sum.inl i)
  have hWordF : c22ActualWordSupport wF = c22ActualFourierCoeffSupport d := by
    ext j
    simp only [wF,c22ActualWordSupport,c22ActualFourierCoeffSupport,
      Finset.mem_filter,Finset.mem_univ,true_and]
  have hWordC : c22ActualWordSupport wC = c22ActualCoordinateCoeffSupport d := by
    ext i
    simp only [wC,c22ActualWordSupport,c22ActualCoordinateCoeffSupport,
      Finset.mem_filter,Finset.mem_univ,true_and]
  have hF0 := c22M10_descended_site_support_card a wF 0 (fun r => (hPattern r).1)
  have hF1 := c22M10_descended_site_support_card b wF 1 (fun r => (hPattern r).2.1)
  have hC0 := c22M10_descended_site_support_card A wC 0 (fun r => (hPattern r).2.2.1)
  have hC1 := c22M10_descended_site_support_card B wC 1 (fun r => (hPattern r).2.2.2)
  have hLive : C22M10TwoChannelLive ξ a b :=
    ⟨c22M10_descended_live_of_owned_site a wF 0 hF0 (hBoth 0).2,
     c22M10_descended_live_of_owned_site b wF 1 hF1 (hBoth 1).2,
     c22M10_descended_live_of_owned_site A wC 0 hC0 (hBoth 0).1,
     c22M10_descended_live_of_owned_site B wC 1 hC1 (hBoth 1).1⟩
  have hTime : (c22PrimeElevenChannelSupportStats ξ a b).1.1 ≤ 10 := by
    change (supportSites a).card + (supportSites b).card ≤ 10
    rw [hF0,hF1,c22M10_actual_word_parities_sum wF,hWordF]
    exact hFourierCap
  have hFrequency : (c22PrimeElevenChannelSupportStats ξ a b).2.1 ≤ 10 := by
    change (supportSites A).card + (supportSites B).card ≤ 10
    rw [hC0,hC1,c22M10_actual_word_parities_sum wC,hWordC]
    exact hCoordinateCap
  unfold C22ActualMatchedM10CaseInputs at hInputs
  obtain ⟨Rigid,InverseRigid,hForward,hReverse⟩ := hInputs a b hLive hTime hFrequency
  have hξ : IsPrimitiveRoot ξ 11 := c22MatchedCyclotomic11Generator_isPrimitiveRoot q
  rcases c22PrimeEleven_either_shore_five_five_of_m10_case_inputs
    hξ a b Rigid InverseRigid hLive hTime hFrequency (fun _ => hForward) hReverse with hF | hC
  · refine Or.inr ?_
    rw [← hWordF]
    exact c22M10_all_literal_parity_at_least_five _ (hF0.symm.trans hF.1) (hF1.symm.trans hF.2)
  · refine Or.inl ?_
    rw [← hWordC]
    exact c22M10_all_literal_parity_at_least_five _ (hC0.symm.trans hC.1) (hC1.symm.trans hC.2)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
