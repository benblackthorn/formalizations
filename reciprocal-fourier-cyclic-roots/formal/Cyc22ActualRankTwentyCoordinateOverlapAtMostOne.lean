module

public import Cyc22ActualRankTwentySingleCut
public import Cyc22ActualRankTwentyMinoritySizes
public import RFProtected_Legendre_Kary_Signed_PrimeFourierSupportBound
public import Mathlib.Data.Finset.Card

public section

/-! Written size11-circuit L22 at the actual Fourier-smaller width three. Cut one original
minority Fourier tag in the dimension-two relation space. The cut relation still has that parity
live by actual pure-parity exclusion. Its prime word has at most two sites; its transform
vanishes off the union of the original selected coordinate masks. Prime uncertainty gives union
size at least ten. No assumption of full support after the cut, arbitrary affine relabelling,
ten-site cap, or overlap-case rank proof. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton
  (fourierEval supportSites prime_fourier_support_bound)

theorem c22RankTwenty_coordinate_omitted_card_eq_overlap_of_width_eleven
    (E : Finset FourierTag22) (hLeft : E.toLeft.card = 11) :
    ((c22RankTwentySelectedCoordinateResidues E 0 ∪
      c22RankTwentySelectedCoordinateResidues E 1)ᶜ).card =
      (c22RankTwentySelectedCoordinateResidues E 0 ∩
        c22RankTwentySelectedCoordinateResidues E 1).card := by
  let U := c22RankTwentySelectedCoordinateResidues E 0
  let V := c22RankTwentySelectedCoordinateResidues E 1
  have hWidth : U.card + V.card = 11 :=
    (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft
  have hTotal := Finset.card_union_add_card_inter U V
  have hAll : ((U ∪ V)ᶜ).card + (U ∪ V).card = 11 := by
    simpa only [ZMod.card] using Finset.card_compl_add_card (U ∪ V)
  change ((U ∪ V)ᶜ).card = (U ∩ V).card
  omega

theorem c22Actual_rankTwenty_coordinate_overlap_le_one_of_fourier_parity_three
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (s : Fin 2) (hThree : (c22RankTwentySelectedFourierResidues E s).card = 3) :
    (c22RankTwentySelectedCoordinateResidues E 0 ∩
      c22RankTwentySelectedCoordinateResidues E 1).card ≤ 1 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  let B := c22RankTwentySelectedFourierResidues E s
  have hCardB : B.card = 3 := hThree
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < B.card by rw [hCardB]; omega)
  let k : ↥E := ⟨Sum.inr (c22ActualSiteAtCRT s x), (Finset.mem_filter.mp hx).2⟩
  obtain ⟨d,hd,hRel,hSelected,hCut⟩ :=
    c22Actual_rankTwenty_exists_relation_zero_at_one_selected_tag q E hLeft hRight hRank k
  let w := c22RankTwentyFourierSlice d s
  have hCutW : w x = 0 := hCut
  have hInputSub : supportSites w ⊆ B.erase x := by
    intro y hy
    have hLive := (c22R2_mem_supportSites w y).1 hy
    have hNe : y ≠ x := by
      intro h
      exact hLive (by simpa only [h] using hCutW)
    exact Finset.mem_erase.mpr ⟨hNe, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hSelected _ hLive⟩⟩
  have hInput : (supportSites w).card ≤ 2 :=
    (Finset.card_le_card hInputSub).trans_eq (by rw [Finset.card_erase_of_mem hx,hCardB])
  obtain ⟨j,_,hjParity,hjLive⟩ :=
    (c22Actual_nonzeroRelation_live_each_shore_parity_of_width_le_eleven q E hCyc
      hLeft.le hRight.le d hd hRel hSelected s).2
  have hjTag : c22ActualSiteParity j = s := Fin.ext hjParity
  have hjRead : c22ActualSiteAtCRT (c22ActualSiteParity j) (c22ActualSiteResidue j) = j :=
    c22ActualSiteCRTEquiv.left_inv j
  rw [hjTag] at hjRead
  have hwLive : ∃ y, w y ≠ 0 := by
    refine ⟨c22ActualSiteResidue j,?_⟩
    change d (Sum.inr (c22ActualSiteAtCRT s (c22ActualSiteResidue j))) ≠ 0
    rw [hjRead]
    exact hjLive
  let U := c22RankTwentySelectedCoordinateResidues E 0
  let V := c22RankTwentySelectedCoordinateResidues E 1
  let a := c22RankTwentyFourierSlice d 0
  let b := c22RankTwentyFourierSlice d 1
  let ξ := c22ActualCRTPrimeRoot q
  have hξ : IsPrimitiveRoot ξ 11 := c22ActualCRTPrimeRoot_isPrimitiveRoot q
  have hCoordZero (t : Fin 2) (y : ZMod 11) (hy : y ∉ c22RankTwentySelectedCoordinateResidues E t) :
      d (Sum.inl (c22ActualSiteAtCRT t y)) = 0 := by
    by_contra hn
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y,hSelected _ hn⟩)
  have hOutSub : supportSites (fourierEval ξ w) ⊆ U ∪ V := by
    intro y hy
    by_contra hOut
    have hU : y ∉ U := fun h => hOut (Finset.mem_union.mpr (Or.inl h))
    have hV : y ∉ V := fun h => hOut (Finset.mem_union.mpr (Or.inr h))
    have hPlus :=
        c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel (c22ActualSiteAtCRT 0 y)
    have hMinus :=
        c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel (c22ActualSiteAtCRT 1 y)
    rw [hCoordZero 0 y hU,
      (c22ActualPositiveTransform_generic_channels q (c22ActualRelationFourierWord d) y).1] at hPlus
    rw [hCoordZero 1 y hV,
      (c22ActualPositiveTransform_generic_channels q
          (c22ActualRelationFourierWord d) y).2] at hMinus
    have hP : fourierEval ξ (fun x => a x + b x) y = 0 := neg_eq_zero.mp hPlus.symm
    have hM : fourierEval ξ (fun x => a x - b x) y = 0 := neg_eq_zero.mp hMinus.symm
    have hBoth := c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b y
    have ha : fourierEval ξ a y = 0 := hBoth.1.mp (by rw [hP,hM,add_zero])
    have hb : fourierEval ξ b y = 0 := hBoth.2.1.mp (by rw [hP,hM,sub_self])
    have hZero : fourierEval ξ w y = 0 := by
      rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) s with h | h
      · simpa only [w,a,h] using ha
      · simpa only [w,b,h] using hb
    exact ((c22R2_mem_supportSites (fourierEval ξ w) y).1 hy) hZero
  have hPrime : 12 ≤ (supportSites w).card + (supportSites (fourierEval ξ w)).card :=
    prime_fourier_support_bound hξ w hwLive
  have hOutBound := Finset.card_le_card hOutSub
  have hWidth : U.card + V.card = 11 :=
    (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft
  have hTotal := Finset.card_union_add_card_inter U V
  change (U ∩ V).card ≤ 1
  omega

theorem c22Actual_rankTwenty_coordinate_overlap_le_one_of_fourier_minority_three
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hThree : c22RankTwentyFourierMinoritySize E = 3) :
    (c22RankTwentySelectedCoordinateResidues E 0 ∩
      c22RankTwentySelectedCoordinateResidues E 1).card ≤ 1 := by
  rcases le_total (c22RankTwentySelectedFourierResidues E 0).card
      (c22RankTwentySelectedFourierResidues E 1).card with h | h
  · exact c22Actual_rankTwenty_coordinate_overlap_le_one_of_fourier_parity_three
      q E hCyc hLeft hRight hRank 0 ((min_eq_left h).symm.trans hThree)
  · exact c22Actual_rankTwenty_coordinate_overlap_le_one_of_fourier_parity_three
      q E hCyc hLeft hRight hRank 1 ((min_eq_right h).symm.trans hThree)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
