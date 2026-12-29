module

public import Cyc22ActualRankTwentyCoordinateTwoSiteExclusion
public import Cyc22ActualRankTwentyFourierPivotDirections
public import Mathlib.Data.Finset.Card

public section

/-! Only the raw literal parity-size window at the balanced C22 midpoint: each smaller parity
size is in 3..5 under the rank-twenty hypothesis. A nonzero actual selected relation detects
every Fourier parity; a singleton is impossible because the two-coordinate map with both literal
keys that singleton would send two equal values to (1,0). Same-q tag swap gives the opposite raw
shore. No width-eleven reduced rigidity, lattice, three-site or general rank-twenty conclusion.
-/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

private theorem c22_rankTwenty_fourierResidues_card_ge_three
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank20 : (c22PhysicalProjectiveDecone q).centralRank E = 20) (s : Fin 2) :
    3 ≤ (c22RankTwentySelectedFourierResidues E s).card := by
  classical
  obtain ⟨i, _, _, _, _, u, _, hOff, hRel, _, hAt, _, _, _⟩ :=
    c22Actual_exists_rankTwentyFourierPivotDirections q E hLeft hRight hRank20
  have hu : u ≠ 0 := fun hz => hAt (congrFun hz (Sum.inr i))
  have hSel (k : FourierTag22) (hk : u k ≠ 0) : k ∈ E := by
    by_contra hOut
    exact hk (hOff k hOut).1
  obtain ⟨j, hjE, hjParity, _⟩ :=
    (c22Actual_nonzeroRelation_live_each_shore_parity_of_width_le_eleven q E hCyc
      hLeft.le hRight.le u hu hRel hSel s).2
  have hParity : c22ActualSiteParity j = s := Fin.ext hjParity
  have hSite : c22ActualSiteAtCRT (c22ActualSiteParity j) (c22ActualSiteResidue j) = j :=
    c22ActualSiteCRTEquiv.left_inv j
  rw [hParity] at hSite
  have hNonempty : (c22RankTwentySelectedFourierResidues E s).Nonempty := by
    refine ⟨c22ActualSiteResidue j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hSite]
    exact hjE
  have hPos := Finset.card_pos.mpr hNonempty
  have hNotOne : (c22RankTwentySelectedFourierResidues E s).card ≠ 1 := by
    intro hOne
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hOne
    have hkPair : c22RankTwentySelectedFourierResidues E s = {k, k} := by simpa using hk
    obtain ⟨d0, _, _, _, _, _, hRead, _, _⟩ :=
      c22Actual_exists_rankTwenty_twoSiteProjectionDirections q E hCyc hLeft hRight
        hRank20 s k k hkPair
    have h0 : c22RankTwentyFourierSlice d0 s k = 1 := congrArg Prod.fst hRead
    have h1 : c22RankTwentyFourierSlice d0 s k = 0 := congrArg Prod.snd hRead
    exact one_ne_zero (h0.symm.trans h1)
  have hNotTwo :=
    c22Actual_rankTwenty_fourierParity_card_ne_two q E hCyc hLeft hRight hRank20 s
  omega

private theorem c22_rankTwenty_min_sizes {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hWidth : a + b = 11) : 3 ≤ min a b ∧ min a b ≤ 5 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    omega
  · rw [min_eq_right hba]
    omega

/-- This does not remove the `(4,5)` oriented case on its own. That
requires the separate two-dimensional reduced rigidity argument. -/
theorem c22Actual_rankTwenty_minority_sizes_between_three_and_five
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank20 : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    let r := min (c22RankTwentySelectedFourierResidues E 0).card
      (c22RankTwentySelectedFourierResidues E 1).card
    let e := min (c22RankTwentySelectedCoordinateResidues E 0).card
      (c22RankTwentySelectedCoordinateResidues E 1).card
    (3 ≤ r ∧ r ≤ 5) ∧ (3 ≤ e ∧ e ≤ 5) := by
  intro r e
  let F := swapSelected22 E
  have hCycF : C22ActualProperBalancedCyclicFlat q F :=
    c22_actualCyclicFlat_swapSelected q E hCyc
  have hRankF : (c22PhysicalProjectiveDecone q).centralRank F = 20 :=
    (c22Actual_centralRank_swapSelected22 q E).trans hRank20
  have hC := (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft
  have hR := (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight
  have hCardF : (c22RankTwentySelectedFourierResidues F 0).card +
      (c22RankTwentySelectedFourierResidues F 1).card = 11 := by
    simpa only [F, c22RankTwenty_selectedFourierResidues_swap] using hC
  have hRightF : F.toRight.card = 11 :=
    (c22RankTwenty_selectedFourierResidueCards_add F).symm.trans hCardF
  have hLeftF : F.toLeft.card = 11 :=
    ((c22Actual_balance_iff_equal_shore_cards q F).mp hCycF.balanced).trans hRightF
  have hFourier (s : Fin 2) : 3 ≤ (c22RankTwentySelectedFourierResidues E s).card :=
    c22_rankTwenty_fourierResidues_card_ge_three q E hCyc hLeft hRight hRank20 s
  have hCoord (s : Fin 2) : 3 ≤ (c22RankTwentySelectedCoordinateResidues E s).card := by
    simpa only [F, c22RankTwenty_selectedFourierResidues_swap] using
      c22_rankTwenty_fourierResidues_card_ge_three q F hCycF hLeftF hRightF hRankF s
  exact ⟨c22_rankTwenty_min_sizes (hFourier 0) (hFourier 1) hR,
    c22_rankTwenty_min_sizes (hCoord 0) (hCoord 1) hC⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
