module

public import Cyc22R3ZeroOverlapLiteralQuadraticSign
public import Cyc22M10ConditionalFiveFiveReceiver

public section

/-! Consume the exact r=3,w=0 arithmetic scope in one given orientation. The spectral frame is
aligned to the two original transforms at the given root. Its capacities are indexed by their
separate time support sizes, so selecting the three-site word only swaps the pair roles, never
the original output masks or the primitive generator. The forward and inverse frames enter
separately. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)
open C22MatchedJointNormalizedCRT (coefficientSupport mem_coefficientSupport)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

theorem c22_r3_coefficientSupport_eq_supportSites {K : Type*} [Field K]
    (w : ZMod 11 → K) : coefficientSupport w = supportSites w := by
  classical
  ext x
  simp only [mem_coefficientSupport,supportSites,Finset.mem_filter,Finset.mem_univ,true_and]

theorem c22_r3_original_spectralSigns {K : Type*} [Field K] (xi : K) (a b : ZMod 11 → K) :
    C22R3SpectralSigns
      (supportSites (fourierEval xi (fun x => a x + b x)))
      (supportSites (fourierEval xi (fun x => a x - b x)))
          (fourierEval xi a) (fourierEval xi b) := by
  classical
  constructor
  · intro x hx
    have hz : fourierEval xi (fun y => a y-b y) x = 0 := by
      simpa only [supportSites,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hx
    rw [c22_fourierEval_sub] at hz
    exact sub_eq_zero.mp hz
  · intro x hx
    have hz : fourierEval xi (fun y => a y+b y) x = 0 := by
      simpa only [supportSites,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hx
    rw [c22_fourierEval_add] at hz
    calc
      fourierEval xi a x = (fourierEval xi a x+fourierEval xi b x)-fourierEval xi b x := by simp
      _ = -fourierEval xi b x := by rw [hz,zero_sub]

namespace C22R3IndependentSpectralPair

variable {q : C22ProjectiveRoot} {fA fB : ZMod 11 → C22MatchedCyclotomic11}
  (W : C22R3IndependentSpectralPair q fA fB)

/-- This selects the larger role without permuting a phase key or
changing the common scale. -/
def swap : C22R3IndependentSpectralPair q fB fA where
  scale := W.scale
  scale_ne_zero := W.scale_ne_zero
  largeInt := W.smallInt
  smallInt := W.largeInt
  large_map := W.small_map
  small_map := W.large_map

end C22R3IndependentSpectralPair

private theorem c22_r3_wzero_false_of_large_small_spectrum
    (q : C22ProjectiveRoot) (xi : C22MatchedCyclotomic11) (hxi : IsPrimitiveRoot xi 11)
    (a b : ZMod 11 → C22MatchedCyclotomic11)
    (W : C22R3IndependentSpectralPair q (fourierEval xi a) (fourierEval xi b))
    (C D : Finset (ZMod 11)) (m : ZMod 11)
    (hSeven : (supportSites a).card = 7) (hThree : (supportSites b).card = 3)
    (hDisjoint : Disjoint C D) (hCover : C ∪ D = Finset.univ.erase m)
    (hSigns : C22R3SpectralSigns C D (fourierEval xi a) (fourierEval xi b))
    (hLarge : C22InReducedPolynomialSpace 6 W.largeReduced)
    (hSmall : C22InReducedPolynomialSpace 2 W.smallReduced)
    (hNot : ¬ C22ReducedChannelsCoincident W.largeReduced W.smallReduced) : False := by
  obtain ⟨ha,hb,eps,heps,hLiteral⟩ :=
    W.literal_shifted_quadraticSign C D m hDisjoint hCover hSigns hLarge hSmall hNot
  have hepsNe : (eps : C22MatchedCyclotomic11) ≠ 0 := Int.cast_ne_zero.mpr
    (heps.elim (fun h => by rw [h]; decide) (fun h => by rw [h]; decide))
  exact c22_r3_seven_three_literal_sign_impossible xi hxi a b m eps hepsNe
    (by rw [c22_r3_coefficientSupport_eq_supportSites]; exact hSeven)
    (by rw [c22_r3_coefficientSupport_eq_supportSites]; exact hThree) ⟨ha,hb⟩ hLiteral

/-- The exact oriented arithmetic record supplies both shore sizes.
The only data beyond that record are the actual calibrated reverse
pair and its separate polynomial capacities. -/
theorem c22_r3_oriented_zero_overlap_of_normalized_spectra
    (q : C22ProjectiveRoot) (xi : C22MatchedCyclotomic11) (hxi : IsPrimitiveRoot xi 11)
    (a b : ZMod 11 → C22MatchedCyclotomic11)
    (W : C22R3IndependentSpectralPair q (fourierEval xi a) (fourierEval xi b))
    (hA : C22InReducedPolynomialSpace ((supportSites a).card-1) W.largeReduced)
    (hB : C22InReducedPolynomialSpace ((supportSites b).card-1) W.smallReduced)
    (R : Prop)
    (hScope : C22M10ThreeMomentScope (c22PrimeElevenChannelSupportStats xi a b) R
      (C22ReducedChannelsCoincident W.largeReduced W.smallReduced))
    (hOverlap : c22M10OutputOverlap xi a b = 0) : False := by
  let C := supportSites (fourierEval xi (fun x => a x+b x))
  let D := supportSites (fourierEval xi (fun x => a x-b x))
  have hTime : (supportSites a).card + (supportSites b).card = 10 := hScope.2.2.2.1
  have hSmallTime : min (supportSites a).card (supportSites b).card = 3 := hScope.2.2.1
  have hOut : C.card+D.card = 10 := hScope.2.2.2.2.1
  have hSmallOut : min C.card D.card = 5 := hScope.2.2.2.2.2
  have hClo := min_le_left C.card D.card
  have hDlo := min_le_right C.card D.card
  have hC : C.card = 5 := by omega
  have hD : D.card = 5 := by omega
  have hInter : (C ∩ D).card = 0 := hOverlap
  have hDisj : Disjoint C D := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hInter)
  obtain ⟨m,hm,_⟩ := c22_r3_disjoint_fives_unique_missing_key C D hC hD hDisj
  have hSigns : C22R3SpectralSigns C D (fourierEval xi a) (fourierEval xi b) :=
    c22_r3_original_spectralSigns xi a b
  have hNot : ¬ C22ReducedChannelsCoincident W.largeReduced W.smallReduced := hScope.2.1
  rcases le_total (supportSites a).card (supportSites b).card with hab | hba
  · have ha : (supportSites a).card = 3 := by simpa only [min_eq_left hab] using hSmallTime
    have hb : (supportSites b).card = 7 := by omega
    exact c22_r3_wzero_false_of_large_small_spectrum q xi hxi b a W.swap C D m hb ha hDisj hm
      hSigns.symm (by rw [hb] at hB; exact hB) (by rw [ha] at hA; exact hA)
      (c22_r3_reverseNoncoincidence_swap hNot)
  · have hb : (supportSites b).card = 3 := by simpa only [min_eq_right hba] using hSmallTime
    have ha : (supportSites a).card = 7 := by omega
    exact c22_r3_wzero_false_of_large_small_spectrum q xi hxi a b W C D m ha hb hDisj hm hSigns
      (by simpa only [ha] using hA) (by simpa only [hb] using hB) hNot

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
