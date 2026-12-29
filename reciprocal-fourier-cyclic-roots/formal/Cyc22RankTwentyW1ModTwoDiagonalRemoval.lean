module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order

public section

/-! The one-overlap rank-twenty diagonal removal is independent of which four-site sign mask
survives the quartic test. An integral signed Fourier row reduces modulo two to a unit on its
diagonal and zero elsewhere. If a row hit a selected column, a different row and a different
non-hit column would give two different residues for the same constant row difference. The
residue target need only be a nontrivial ring, not a field. The prime geometric sum, root unit
and given row-difference identities are explicit inputs. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Fourier sum with negative signs on the chosen set over a commutative ring. -/
@[expose] def c22RankTwentyW1IntegralSignedSum {R : Type*} [CommRing R]
    (ξ : R) (T : Finset (ZMod 11)) (v : ZMod 11) : R :=
  ∑ y : ZMod 11, (if y ∈ T then (-1 : R) else 1) * ξ ^ (v * y).val

/-- Integral signed sum at the column displacement times the row phase. -/
@[expose] def c22RankTwentyW1IntegralRow {R : Type*} [CommRing R]
    (ξ : R) (T : Finset (ZMod 11)) (x j : ZMod 11) : R :=
  ξ ^ x.val * c22RankTwentyW1IntegralSignedSum ξ T (j - x)

theorem c22_rankTwenty_w1_integral_signedSum_mod_two
    {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (hTwo : (2 : S) = 0)
    (ξ : R) (T : Finset (ZMod 11))
    (hGeom : ∀ v : ZMod 11, (∑ y : ZMod 11, ξ ^ (v * y).val) =
      if v = 0 then (11 : R) else 0)
    (v : ZMod 11) :
    ρ (c22RankTwentyW1IntegralSignedSum ξ T v) = if v = 0 then (1 : S) else 0 := by
  have hNeg : (-1 : S) = 1 := by
    have h : (1 : S) + 1 = 0 := one_add_one_eq_two.trans hTwo
    exact (eq_neg_of_add_eq_zero_left h).symm
  have hEleven : (11 : S) = 1 := by
    calc
      _ = (2 : S) * 5 + 1 := by norm_num
      _ = _ := by rw [hTwo, zero_mul, zero_add]
  calc
    _ = ∑ y : ZMod 11, ρ (ξ ^ (v * y).val) := by
      rw [c22RankTwentyW1IntegralSignedSum, map_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      by_cases hy : y ∈ T
      · simp only [ite_eq_left hy, map_mul, map_neg, map_one, hNeg, one_mul]
      · simp only [ite_eq_right hy, one_mul]
    _ = ρ (∑ y : ZMod 11, ξ ^ (v * y).val) := by rw [map_sum]
    _ = _ := by
      rw [hGeom v]
      by_cases hv : v = 0
      · simp only [ite_eq_left hv, map_ofNat, hEleven]
      · simp only [ite_eq_right hv, map_zero]

theorem c22_rankTwenty_w1_integral_row_mod_two_diagonal
    {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (hTwo : (2 : S) = 0)
    (ξ : R) (T : Finset (ZMod 11))
    (hGeom : ∀ v : ZMod 11, (∑ y : ZMod 11, ξ ^ (v * y).val) =
      if v = 0 then (11 : R) else 0)
    (x j : ZMod 11) :
    ρ (c22RankTwentyW1IntegralRow ξ T x j) =
      if j = x then ρ (ξ ^ x.val) else 0 := by
  rw [c22RankTwentyW1IntegralRow, map_mul,
    c22_rankTwenty_w1_integral_signedSum_mod_two ρ hTwo ξ T hGeom]
  by_cases h : j = x
  · simp only [h, sub_self, ite_true, mul_one]
  · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h, mul_zero]

/-- For the original (or simultaneously affine-relabelled) rows C
and columns B, a constant integral row difference precludes any
literal diagonal hit. No hypothesis on the surviving sign mask
beyond its being a sign word is used. -/
theorem c22_rankTwenty_w1_disjoint_of_integral_constant_row_differences
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (ρ : R →+* S) (hTwo : (2 : S) = 0) (ξ : R) (hUnit : IsUnit ξ)
    (T B C : Finset (ZMod 11))
    (hGeom : ∀ v : ZMod 11, (∑ y : ZMod 11, ξ ^ (v * y).val) =
      if v = 0 then (11 : R) else 0)
    (hB : 3 ≤ B.card) (hC : 2 ≤ C.card)
    (hRows : ∀ x ∈ C, ∀ z ∈ C, ∀ j ∈ B, ∀ k ∈ B,
      c22RankTwentyW1IntegralRow ξ T x j - c22RankTwentyW1IntegralRow ξ T z j =
        c22RankTwentyW1IntegralRow ξ T x k - c22RankTwentyW1IntegralRow ξ T z k) :
    Disjoint C B := by
  apply Finset.disjoint_left.mpr
  intro x hxC hxB
  have hOne : ({x} : Finset (ZMod 11)).card < C.card := by
    rw [Finset.card_singleton]
    omega
  obtain ⟨z,hzC,hzNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hOne
  have hz : z ≠ x := fun h => hzNot (by simp [h])
  have hTwoSites : ({x,z} : Finset (ZMod 11)).card < B.card := by
    rw [Finset.card_pair hz.symm]
    omega
  obtain ⟨j,hjB,hjNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hTwoSites
  have hjx : j ≠ x := fun h => hjNot (by simp [h])
  have hjz : j ≠ z := fun h => hjNot (by simp [h])
  have h := congrArg ρ (hRows x hxC z hzC x hxB j hjB)
  have hZero : ρ (ξ ^ x.val) = 0 := by
    simpa only [map_sub, c22_rankTwenty_w1_integral_row_mod_two_diagonal ρ hTwo ξ T hGeom,
      ite_true, ite_eq_right hz.symm, ite_eq_right hjx, ite_eq_right hjz, sub_zero] using h
  exact ((hUnit.pow x.val).map ρ).ne_zero hZero

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
