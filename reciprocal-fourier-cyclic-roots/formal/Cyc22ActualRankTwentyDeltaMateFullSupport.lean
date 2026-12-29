module

public import Cyc22ActualRankTwentyDeltaOutputSigns
public import Cyc22RankTwentyDeltaSignedFourierReadback

public section

/-! The original tagged C22 two-site projection branch at width eleven. A supplied delta forces
the opposite Fourier parity to have full support when both physical coordinate parities are
present. No existence of a projection minor, geometric implication, global rank-twenty
exclusion, or other case is asserted. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

theorem c22Actual_rankTwenty_delta_mate_support_eq_univ
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSelected : ∀ i, d i ≠ 0 → i ∈ E) (s : Fin 2) (j : ZMod 11)
    (hDelta : supportSites (c22RankTwentyFourierSlice d s) = {j})
    (hCover : c22RankTwentySelectedCoordinateResidues E 0 ∪
      c22RankTwentySelectedCoordinateResidues E 1 = Finset.univ)
    (hWidth : E.toLeft.card = 11)
    (hPlus : (c22RankTwentySelectedCoordinateResidues E 0).Nonempty)
    (hMinus : (c22RankTwentySelectedCoordinateResidues E 1).Nonempty) :
    supportSites (c22RankTwentyFourierSlice d (c22RankTwentyOppositeParity s)) =
      Finset.univ := by
  classical
  let ξ := c22ActualCRTPrimeRoot q
  let δ := c22RankTwentyFourierSlice d s
  let w := c22RankTwentyFourierSlice d (c22RankTwentyOppositeParity s)
  let T := c22RankTwentySelectedCoordinateResidues E 1
  have P := c22Actual_rankTwenty_delta_output_signs_of_width_eleven q E d hRel hSelected s
    hWidth hCover
  have hSign (y : ZMod 11) : fourierEval ξ w y =
      algebraMap ℤ ℂ (c22R2IntegerSign T y) * fourierEval ξ δ y := by
    have hy := P.signed y
    change fourierEval ξ w y = (if y ∈ T then (-1 : ℂ) else 1) * fourierEval ξ δ y at hy
    by_cases hm : y ∈ T
    · simpa only [c22R2IntegerSign, ite_eq_left hm, map_neg, map_one] using hy
    · simpa only [c22R2IntegerSign, ite_eq_right hm, map_one] using hy
  have hNo : ∃ y : ZMod 11, y ∉ T := by
    obtain ⟨y, hy⟩ := hPlus
    exact ⟨y, Finset.disjoint_left.mp P.disjoint hy⟩
  have hLive (x : ZMod 11) : w x ≠ 0 :=
    c22_rankTwenty_delta_mate_nonzero_at_every_key (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
      δ w j hDelta T hMinus hNo hSign x
  apply Finset.ext
  intro x
  exact ⟨fun _ => Finset.mem_univ x, fun _ => (c22R2_mem_supportSites w x).2 (hLive x)⟩

/-- The second selected Fourier parity has width nine, not eleven;
the projection certificate itself remains a hypothesis. -/
theorem c22Actual_rankTwenty_widthEleven_false_of_supplied_projection_minor
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (d0 d1 : FourierTag22 → ℂ)
    (hRel0 : (∑ i : FourierTag22, d0 i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hRel1 : (∑ i : FourierTag22, d1 i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSel0 : ∀ i, d0 i ≠ 0 → i ∈ E) (hSel1 : ∀ i, d1 i ≠ 0 → i ∈ E)
    (s : Fin 2) (j0 j1 : ZMod 11)
    (hTwo : c22RankTwentySelectedFourierResidues E s = {j0, j1})
    (hMinor : c22RankTwentyDeltaMinor d0 d1 s j0 j1 ≠ 0)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hPlus : (c22RankTwentySelectedCoordinateResidues E 0).Nonempty)
    (hMinus : (c22RankTwentySelectedCoordinateResidues E 1).Nonempty) : False := by
  classical
  let d := c22RankTwentyDeltaCombination d0 d1 s j1
  obtain ⟨_, hRel, hSel, _, _, hDelta, hCover⟩ :=
    c22Actual_rankTwenty_delta_from_two_selected_relations q E d0 d1
      hRel0 hRel1 hSel0 hSel1 s j0 j1 hTwo hMinor
  have hFull := c22Actual_rankTwenty_delta_mate_support_eq_univ q E d hRel hSel s j0
    hDelta hCover hLeft hPlus hMinus
  have hSub : (Finset.univ : Finset (ZMod 11)) ⊆
      c22RankTwentySelectedFourierResidues E (c22RankTwentyOppositeParity s) := by
    intro x hx
    have hMem : x ∈ supportSites (c22RankTwentyFourierSlice d (c22RankTwentyOppositeParity s)) := by
      rw [hFull]
      exact hx
    have h := (c22R2_mem_supportSites _ x).1 hMem
    change d (Sum.inr (c22ActualSiteAtCRT (c22RankTwentyOppositeParity s) x)) ≠ 0 at h
    exact Finset.mem_filter.mpr ⟨hx, hSel _ h⟩
  have hOther : 11 ≤
      (c22RankTwentySelectedFourierResidues E (c22RankTwentyOppositeParity s)).card := by
    simpa only [Finset.card_univ, ZMod.card] using Finset.card_le_card hSub
  have hNe : j0 ≠ j1 := by
    intro h
    subst j1
    exact hMinor (by simp [c22RankTwentyDeltaMinor, mul_comm])
  have hSmall : (c22RankTwentySelectedFourierResidues E s).card = 2 := by
    rw [hTwo, Finset.card_pair hNe]
  have hCount := (c22RankTwenty_selectedFourierResidueCards_add E).trans hRight
  rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) s with hs | hs
  · subst s
    change 11 ≤ (c22RankTwentySelectedFourierResidues E 1).card at hOther
    omega
  · subst s
    change 11 ≤ (c22RankTwentySelectedFourierResidues E 0).card at hOther
    omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
