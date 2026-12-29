module

import Cyc22SquareKeys
public import Cyc22RankTwentyW1PoweredIntegralRoot
public import Cyc22ActualRankTwentyW1AffineNormalizedBPlane
public import Cyc22RankTwentyW1RectangleKernel
public import Cyc22ActualRankTwentyDeltaOutputSigns

public section

/-! Exact rectangle on the original C22 time keys. First remove a literal diagonal hit using the
named integral ring modulo (2). Then return to the same root in characteristic zero; the
unsigned sum vanishes off the diagonal and the remaining factor -2 can be cancelled there. No
affine change of time labels and no coefficient moment or rank conclusion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

private theorem c22_w1_map_integral_row {R : Type*} [CommRing R]
    (f : R →+* ℂ) (η : R) (T : Finset (ZMod 11)) (x j : ZMod 11) :
    f (c22RankTwentyW1IntegralRow η T x j) = c22RankTwentyW1IntegralRow (f η) T x j := by
  have hSign (y : ZMod 11) : f (if y ∈ T then (-1 : R) else 1) =
      if y ∈ T then (-1 : ℂ) else 1 := by
    by_cases hy : y ∈ T
    · simp only [ite_eq_left hy, map_neg, map_one]
    · simp only [ite_eq_right hy, map_one]
  simp only [c22RankTwentyW1IntegralRow, c22RankTwentyW1IntegralSignedSum,
    map_mul, map_pow, map_sum, hSign]

private theorem c22_w1_off_diagonal_row
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11) (T : Finset (ZMod 11))
    (hGeom : ∀ v : ZMod 11, (∑ y : ZMod 11, ζ ^ (v*y).val) = if v = 0 then (11 : ℂ) else 0)
    (x j : ZMod 11) (hOff : j ≠ x) :
    c22RankTwentyW1IntegralRow ζ T x j =
      -(2 : ℂ) * c22RankTwentyW1RectangleKernel ζ T x j := by
  have hFilter : (Finset.univ : Finset (ZMod 11)).filter (fun y => y ∈ T) = T := by
    ext y
    simp
  have hSelection :
      (∑ y : ZMod 11, if y ∈ T then ζ ^ ((j-x)*y).val else 0) =
        ∑ y ∈ T, ζ ^ ((j-x)*y).val := by
    rw [← Finset.sum_filter, hFilter]
  have hOffSum : c22RankTwentyW1IntegralSignedSum ζ T (j-x) =
      -(2 : ℂ) * (∑ y ∈ T, ζ ^ ((j-x)*y).val) := by
    calc
      _ = ∑ y : ZMod 11, (ζ ^ ((j-x)*y).val -
          2 * (if y ∈ T then ζ ^ ((j-x)*y).val else 0)) := by
        unfold c22RankTwentyW1IntegralSignedSum
        refine Finset.sum_congr rfl ?_
        intro y _
        by_cases hy : y ∈ T
        · simp only [ite_eq_left hy]
          ring
        · simp only [ite_eq_right hy, one_mul, mul_zero, sub_zero]
      _ = (∑ y : ZMod 11, ζ ^ ((j-x)*y).val) - 2 * (∑ y ∈ T, ζ ^ ((j-x)*y).val) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSelection]
      _ = _ := by
        rw [hGeom (j-x), ite_eq_right (sub_ne_zero.mpr hOff), zero_sub, neg_mul]
  have hWithPhase :
      ζ ^ x.val * (∑ y ∈ T, ζ ^ ((j-x)*y).val) =
        c22RankTwentyW1RectangleKernel ζ T x j := by
    rw [Finset.mul_sum, c22RankTwentyW1RectangleKernel]
    refine Finset.sum_congr rfl ?_
    intro y _
    change c22R2PrimeCharacter ζ x * c22R2PrimeCharacter ζ ((j-x)*y) =
      ζ ^ (y*j-(y-1)*x).val
    rw [← c22R2PrimeCharacter_add hζ]
    have hExponent : x + (j-x)*y = y*j-(y-1)*x := by ring
    rw [hExponent]; rfl
  calc
    _ = -(2 : ℂ) * (ζ ^ x.val * (∑ y ∈ T, ζ ^ ((j-x)*y).val)) := by
      rw [c22RankTwentyW1IntegralRow, hOffSum]; ring
    _ = _ := by rw [hWithPhase]

/-- The integral rectangle itself implies disjointness in actual labels
and the complex additive rectangle at the powered root. -/
theorem c22_rankTwenty_w1_complex_rectangle_of_matched_power_integral_rows
    (q : C22ProjectiveRoot) (s : ZMod 11) (hs : s ≠ 0)
    (T C B : Finset (ZMod 11)) (hB : 3 ≤ B.card) (hC : 2 ≤ C.card)
    (hRows : ∀ x ∈ C, ∀ z ∈ C, ∀ j ∈ B, ∀ k ∈ B,
      c22RankTwentyW1IntegralRow (c22MatchedCyclotomic11IntegralGenerator q ^ s.val) T x j -
        c22RankTwentyW1IntegralRow (c22MatchedCyclotomic11IntegralGenerator q ^ s.val) T z j =
      c22RankTwentyW1IntegralRow (c22MatchedCyclotomic11IntegralGenerator q ^ s.val) T x k -
        c22RankTwentyW1IntegralRow (c22MatchedCyclotomic11IntegralGenerator q ^ s.val) T z k) :
    Disjoint C B ∧ C22RankTwentyW1AdditiveRectangle (c22ActualCRTPrimeRoot q ^ s.val) T C B := by
  let η := c22MatchedCyclotomic11IntegralGenerator q ^ s.val
  let ζ := c22ActualCRTPrimeRoot q ^ s.val
  have hUnit : IsUnit η :=
    (c22_rankTwenty_w1_power_integral_isPrimitiveRoot q s hs).isUnit (by decide)
  let := c22MatchedCyclotomic11ModTwo_nontrivial q
  have hDis : Disjoint C B :=
    c22_rankTwenty_w1_disjoint_of_integral_constant_row_differences
      c22MatchedCyclotomic11ModTwoMap c22MatchedCyclotomic11ModTwo_two_eq_zero η hUnit T B C
      (c22_rankTwenty_w1_power_integral_geometric_sum q s hs) hB hC hRows
  refine ⟨hDis, ?_⟩
  unfold C22RankTwentyW1AdditiveRectangle
  intro x hx z hz j hj k hk
  let f := c22RankTwentyW1IntegralEmbedding q
  have hImage : f η = ζ := c22_rankTwenty_w1_integralEmbedding_power q s
  have hEntry (u : ZMod 11) (hu : u ∈ C) (v : ZMod 11) (hv : v ∈ B) :
      f (c22RankTwentyW1IntegralRow η T u v) =
        -(2 : ℂ) * c22RankTwentyW1RectangleKernel ζ T u v := by
    have hOff : v ≠ u := fun h => Finset.disjoint_left.mp hDis hu (h ▸ hv)
    rw [c22_w1_map_integral_row, hImage]
    exact c22_w1_off_diagonal_row ζ (c22_rankTwenty_w1_power_actual_isPrimitiveRoot q s hs) T
      (c22_rankTwenty_w1_power_actual_geometric_sum q s hs) u v hOff
  have h := congrArg f (hRows x hx z hz j hj k hk)
  change f (c22RankTwentyW1IntegralRow η T x j - c22RankTwentyW1IntegralRow η T z j) =
    f (c22RankTwentyW1IntegralRow η T x k - c22RankTwentyW1IntegralRow η T z k) at h
  rw [map_sub, map_sub, hEntry x hx j hj, hEntry z hz j hj, hEntry x hx k hk, hEntry z hz k hk] at h
  simp only [← mul_sub] at h
  exact mul_left_cancel₀ (by norm_num : -(2 : ℂ) ≠ 0) h

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → c22_w1_finTwo_cases

/-- The actual affine frequency chart gives the complex rectangle with
no change to either physical time mask. The nonzero power comes from
the shared-minus-absent distance of the supplied literal chart. -/
theorem c22Actual_rankTwenty_w1_disjoint_complex_rectangle
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (aTag bTag : Fin 2) (hTags : aTag ≠ bTag)
    (hThree : (c22RankTwentySelectedFourierResidues E bTag).card = 3)
    (S : C22RankTwentyW1OutputSites E) (t : Fin 2) :
    let B := c22RankTwentySelectedFourierResidues E bTag
    let C := (c22RankTwentySelectedFourierResidues E aTag)ᶜ
    let T := S.normalizedMinorExclusive t
    Disjoint C B ∧ C22RankTwentyW1AdditiveRectangle
      (c22ActualCRTPrimeRoot q ^ (S.shared-S.absent).val) T C B := by
  intro B C T
  have hB : B.card = 3 := hThree
  have hAB : (c22RankTwentySelectedFourierResidues E aTag).card + B.card = 11 := by
    have hPairs := c22RankTwenty_selectedFourierResidueCards_add E
    rw [hRight] at hPairs
    rcases c22_w1_finTwo_cases aTag with ha | ha <;>
      rcases c22_w1_finTwo_cases bTag with hb | hb
    · exact False.elim (hTags (ha.trans hb.symm))
    · simpa only [B, ha, hb] using hPairs
    · simpa only [B, ha, hb, Nat.add_comm] using hPairs
    · exact False.elim (hTags (ha.trans hb.symm))
  have hCA : C.card + (c22RankTwentySelectedFourierResidues E aTag).card = 11 := by
    simpa only [C, ZMod.card] using
      Finset.card_compl_add_card (c22RankTwentySelectedFourierResidues E aTag)
  have hC : 2 ≤ C.card := by omega
  have hS : S.shared-S.absent ≠ 0 := sub_ne_zero.mpr S.shared_ne_absent
  exact c22_rankTwenty_w1_complex_rectangle_of_matched_power_integral_rows
    q (S.shared-S.absent) hS T C B hB.ge hC
    (c22Actual_rankTwenty_w1_integral_rows_of_actual_affine_chart
      q E hCyc hLeft hRight hRank aTag bTag hTags hThree S t)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
