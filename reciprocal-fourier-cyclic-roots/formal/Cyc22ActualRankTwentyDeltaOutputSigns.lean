module

public import Cyc22ActualRankTwentyDeltaFromTwoRelations
public import Cyc22ActualCRTChannelSupport
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Sum

public section

/-! A literal width-eleven coordinate shore which covers all eleven base keys is a disjoint
partition, not a cap-ten omitted-key chart. An actual selected relation then has equal prime
transforms on physical parity 0 and opposite transforms on parity 1. Same root q^12. No proof of
the projection minor's existence, no lattice/rank assertion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

private theorem c22_rankTwenty_residueCards_add (W : Finset (Fin 22)) :
    (Finset.univ.filter (fun r => c22ActualSiteAtCRT 0 r ∈ W)).card +
      (Finset.univ.filter (fun r => c22ActualSiteAtCRT 1 r ∈ W)).card = W.card := by
  classical
  let w : Fin 22 → ℂ := fun a => if a ∈ W then 1 else 0
  have hWord : c22ActualWordSupport w = W := by
    ext a
    by_cases h : a ∈ W <;> simp [c22ActualWordSupport, w, h]
  have hParity (s : Fin 2) :
      supportSites (c22ActualCRTParityWord w s) =
        Finset.univ.filter (fun r => c22ActualSiteAtCRT s r ∈ W) := by
    ext r
    simp only [c22R2_mem_supportSites, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : c22ActualSiteAtCRT s r ∈ W <;> simp [c22ActualCRTParityWord, w, h]
  have hSum := c22Actual_wordSupport_card_eq_crtParityCards w
  rw [hWord, hParity 0, hParity 1] at hSum
  exact hSum.symm

theorem c22RankTwenty_selectedCoordinateResidueCards_add (E : Finset FourierTag22) :
    (c22RankTwentySelectedCoordinateResidues E 0).card +
      (c22RankTwentySelectedCoordinateResidues E 1).card = E.toLeft.card := by
  simpa only [c22RankTwentySelectedCoordinateResidues, Finset.mem_toLeft] using
    c22_rankTwenty_residueCards_add E.toLeft

theorem c22RankTwenty_selectedFourierResidueCards_add (E : Finset FourierTag22) :
    (c22RankTwentySelectedFourierResidues E 0).card +
      (c22RankTwentySelectedFourierResidues E 1).card = E.toRight.card := by
  simpa only [c22RankTwentySelectedFourierResidues, Finset.mem_toRight] using
    c22_rankTwenty_residueCards_add E.toRight

/-- Parity complementary to the given rank-twenty slice. -/
@[expose] def c22RankTwentyOppositeParity (s : Fin 2) : Fin 2 :=
  if s = 0 then 1 else 0

/-- Partition of coordinate residues with the associated signed transform relation. -/
structure C22RankTwentyDeltaOutputSigns (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (d : FourierTag22 → ℂ) (s : Fin 2) : Prop where
  cover : c22RankTwentySelectedCoordinateResidues E 0 ∪
    c22RankTwentySelectedCoordinateResidues E 1 = Finset.univ
  disjoint : Disjoint (c22RankTwentySelectedCoordinateResidues E 0)
    (c22RankTwentySelectedCoordinateResidues E 1)
  signed (y : ZMod 11) :
    fourierEval (c22ActualCRTPrimeRoot q)
        (c22RankTwentyFourierSlice d (c22RankTwentyOppositeParity s)) y =
      (if y ∈ c22RankTwentySelectedCoordinateResidues E 1 then (-1 : ℂ) else 1) *
        fourierEval (c22ActualCRTPrimeRoot q) (c22RankTwentyFourierSlice d s) y

/-- At a physical minus key the sign is negative even when the chosen
delta is in parity 0, since each of the two signs is its own inverse. -/
theorem c22Actual_rankTwenty_delta_output_signs_of_width_eleven
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSelected : ∀ i, d i ≠ 0 → i ∈ E) (s : Fin 2) (hWidth : E.toLeft.card = 11)
    (hCover : c22RankTwentySelectedCoordinateResidues E 0 ∪
      c22RankTwentySelectedCoordinateResidues E 1 = Finset.univ) :
    C22RankTwentyDeltaOutputSigns q E d s := by
  classical
  let U := c22RankTwentySelectedCoordinateResidues E 0
  let V := c22RankTwentySelectedCoordinateResidues E 1
  let ξ := c22ActualCRTPrimeRoot q
  let a := c22RankTwentyFourierSlice d 0
  let b := c22RankTwentyFourierSlice d 1
  have hUV : U ∪ V = Finset.univ := hCover
  have hCards : U.card + V.card = 11 :=
    (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hWidth
  have hDisj : Disjoint U V := Finset.card_union_eq_card_add_card.mp (by
    rw [hUV, Finset.card_univ, ZMod.card, hCards])
  have hOff (t : Fin 2) (y : ZMod 11) (hy : y ∉ c22RankTwentySelectedCoordinateResidues E t) :
      d (Sum.inl (c22ActualSiteAtCRT t y)) = 0 := by
    by_contra hn
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hSelected _ hn⟩)
  have hPos (y : ZMod 11) (hy : y ∈ U) : fourierEval ξ a y = fourierEval ξ b y := by
    have hz := hOff 1 y (Finset.disjoint_left.mp hDisj hy)
    have hAt := c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel (c22ActualSiteAtCRT 1 y)
    rw [hz, (c22ActualPositiveTransform_generic_channels q
        (c22ActualRelationFourierWord d) y).2] at hAt
    change 0 = -fourierEval ξ (fun r => a r - b r) y at hAt
    apply sub_eq_zero.mp
    simpa only [fourierEval, sub_mul, Finset.sum_sub_distrib] using (neg_eq_zero.mp hAt.symm)
  have hNeg (y : ZMod 11) (hy : y ∈ V) : fourierEval ξ a y = -fourierEval ξ b y := by
    have hz := hOff 0 y (Finset.disjoint_left.mp hDisj.symm hy)
    have hAt := c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel (c22ActualSiteAtCRT 0 y)
    rw [hz, (c22ActualPositiveTransform_generic_channels q
        (c22ActualRelationFourierWord d) y).1] at hAt
    change 0 = -fourierEval ξ (fun r => a r + b r) y at hAt
    apply eq_neg_of_add_eq_zero_left
    simpa only [fourierEval, add_mul, Finset.sum_add_distrib] using (neg_eq_zero.mp hAt.symm)
  refine ⟨hCover, hDisj, ?_⟩
  intro y
  have hOr : y ∈ U ∨ y ∈ V := Finset.mem_union.mp (hUV.symm ▸ Finset.mem_univ y)
  rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) s with hs | hs
  · subst s
    change fourierEval ξ b y = (if y ∈ V then (-1 : ℂ) else 1) * fourierEval ξ a y
    rcases hOr with hy | hy
    · rw [ite_eq_right (Finset.disjoint_left.mp hDisj hy), one_mul]
      exact (hPos y hy).symm
    · rw [ite_eq_left hy, neg_one_mul, hNeg y hy, neg_neg]
  · subst s
    change fourierEval ξ a y = (if y ∈ V then (-1 : ℂ) else 1) * fourierEval ξ b y
    rcases hOr with hy | hy
    · rw [ite_eq_right (Finset.disjoint_left.mp hDisj hy), one_mul]
      exact hPos y hy
    · rw [ite_eq_left hy, neg_one_mul]
      exact hNeg y hy

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
