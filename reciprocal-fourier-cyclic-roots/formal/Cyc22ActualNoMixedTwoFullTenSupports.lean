module

public import Cyc22ActualMixedCapTenParityObstruction
public import Cyc22M10NoTwoFullShoreTotals

public section

/-! The actual same-root cap-ten witness cannot have both literal support totals equal to ten
and all four parity channels live. Select one rational cyclotomic pair by exact
four-zero-pattern descent at q^12. Read total equalities from the original tagged coefficients,
not just upper bounds. The numerical bound uses exactly the existing two-direction M10
rigid/nonrigid, prime, Paley-four and moment fields, together with the exact five-sign
size-seven support theorem. This is a supported-relation result, not yet a flat or cyclic-flat
exclusion. It does not use the width-at-most-nine theorem. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

theorem c22ActualMatchedM10_no_twoFullTenShoreTotals
    (q : C22ProjectiveRoot) (a b : ZMod 11 → C22MatchedCyclotomic11)
    (hLive : C22M10TwoChannelLive c22MatchedCyclotomic11Generator a b)
    (hTime : (c22M10MatchedForwardStats a b).1.1 = 10)
    (hFrequency : (c22M10MatchedForwardStats a b).2.1 = 10) : False := by
  have hInputs : C22ActualMatchedM10CaseInputs :=
    c22ActualMatchedM10CaseInputs_of_remaining q
      (c22ActualMatchedM10RemainingCaseInputs_of_exceptional q
        (c22ActualMatchedM10ExceptionalCaseInputs_of_momentOnly q
          (c22ActualMatchedM10MomentOnlyInputs_of_overlap_fields q)))
  unfold C22ActualMatchedM10CaseInputs at hInputs
  obtain ⟨R,I,hForward,hReverse⟩ := hInputs a b hLive hTime.le hFrequency.le
  exact c22PrimeEleven_no_both_totals_ten_of_m10_case_inputs
    (c22MatchedCyclotomic11Generator_isPrimitiveRoot q) a b R I hLive
    hTime hFrequency hForward hReverse

private theorem c22M10_descended_literal_parity_word_readback {K : Type*} [Field K]
    (f : ZMod 11 → K) (w : Fin 22 → ℂ) (s : Fin 2)
    (hPattern : ∀ r, f r = 0 ↔ w (c22ActualSiteAtCRT s r) = 0) :
    supportSites f = supportSites (c22ActualCRTParityWord w s) ∧
      ((∃ x : Fin 22, x.val % 2 = s.val ∧ w x ≠ 0) → f ≠ 0) := by
  classical
  constructor
  · ext r
    rw [supportSites,supportSites,Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right (fun _ => not_congr (hPattern r))
  · rintro ⟨x,hParity,hx⟩ hZero
    have hs : c22ActualSiteParity x = s := Fin.ext hParity
    have hSite : c22ActualSiteAtCRT (c22ActualSiteParity x) (c22ActualSiteResidue x) = x :=
      c22ActualSiteCRTEquiv.left_inv x
    rw [hs] at hSite
    have hw := (hPattern (c22ActualSiteResidue x)).mp (congrFun hZero (c22ActualSiteResidue x))
    rw [hSite] at hw
    exact hx hw

/-- This contradicts a relation whose full literal Fourier and
coordinate shores both have size ten and are each mixed. -/
theorem c22Actual_no_mixedRelation_of_both_literal_supports_ten
    (q : C22ProjectiveRoot) (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hCoordinate : (c22ActualCoordinateCoeffSupport d).card = 10)
    (hFourier : (c22ActualFourierCoeffSupport d).card = 10)
    (hBoth : ∀ s : Fin 2,
      (∃ x : Fin 22, x.val % 2 = s.val ∧ d (Sum.inl x) ≠ 0) ∧
      (∃ x : Fin 22, x.val % 2 = s.val ∧ d (Sum.inr x) ≠ 0)) : False := by
  classical
  obtain ⟨a,b,hPattern⟩ :=
    c22Actual_relation_crtExactFourZeroPatterns_over_matchedCyclotomic11 q d hRel
  let A := c22M10MatchedForwardPlus a b
  let B := c22M10MatchedForwardMinus a b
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
  obtain ⟨hF0,hLiveF0⟩ := c22M10_descended_literal_parity_word_readback a wF 0
    (fun r => (hPattern r).1)
  obtain ⟨hF1,hLiveF1⟩ := c22M10_descended_literal_parity_word_readback b wF 1
    (fun r => (hPattern r).2.1)
  obtain ⟨hC0,hLiveC0⟩ := c22M10_descended_literal_parity_word_readback A wC 0
    (fun r => (hPattern r).2.2.1)
  obtain ⟨hC1,hLiveC1⟩ := c22M10_descended_literal_parity_word_readback B wC 1
    (fun r => (hPattern r).2.2.2)
  have hLive : C22M10TwoChannelLive c22MatchedCyclotomic11Generator a b :=
    ⟨hLiveF0 (hBoth 0).2,hLiveF1 (hBoth 1).2,hLiveC0 (hBoth 0).1,hLiveC1 (hBoth 1).1⟩
  have hTime : (c22M10MatchedForwardStats a b).1.1 = 10 := by
    change (supportSites a).card + (supportSites b).card = 10
    rw [hF0,hF1,← c22Actual_wordSupport_card_eq_crtParityCards wF,hWordF]
    exact hFourier
  have hFreq : (c22M10MatchedForwardStats a b).2.1 = 10 := by
    change (supportSites A).card + (supportSites B).card = 10
    rw [hC0,hC1,← c22Actual_wordSupport_card_eq_crtParityCards wC,hWordC]
    exact hCoordinate
  exact c22ActualMatchedM10_no_twoFullTenShoreTotals q a b hLive hTime hFreq

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
