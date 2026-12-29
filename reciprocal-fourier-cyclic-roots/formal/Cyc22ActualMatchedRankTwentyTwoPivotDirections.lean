module

public import Cyc22ActualRankTwentyFourierPivotDirections
public import Cyc22ActualMatchedCyclotomic11Field
public import Cyc22FiniteExactSupportDescent
public import Cyc22LiteralTwoColumnDivisorPivot
public import Mathlib.LinearAlgebra.Pi

public section

/-! Exact original-tag descent at the matched order-eleven root. The rows consist of the
identity on each literal coefficient and the actual coordinate probes of the Fourier form
relation. Descent at those rows gives a matched-field relation and preserves every literal zero.
Apply independently to the two already chosen complex pivot directions. Their diagonal nonzero
pivot minor proves independence over the field. No integral normalization, plane lattice
saturation, or rank-twenty exclusion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

attribute [local instance] c22MatchedCyclotomic11Field

/-- The exact physical coefficient in the matched field, indexed by the
original label and original coordinate. -/
@[expose] def c22MatchedFieldTaggedCoefficient : FourierTag22 → Fin 22 → C22MatchedCyclotomic11
  | .inl j, a => if a = j then 1 else 0
  | .inr j, a => (-1) ^ ((c22ActualSiteParity j).val * (c22ActualSiteParity a).val) *
      c22MatchedCyclotomic11Generator ^
          ((c22ActualSiteResidue j).val * (c22ActualSiteResidue a).val)

theorem c22MatchedFieldTaggedCoefficient_map (q : C22ProjectiveRoot) (k : FourierTag22)
    (a : Fin 22) :
    c22MatchedCyclotomic11Embedding q (c22MatchedFieldTaggedCoefficient k a) =
      (c22PhysicalProjectiveDecone q).coefficient k a := by
  cases k with
  | inl j =>
      rw [c22PhysicalProjective_coordinateCoefficient]
      by_cases h : a = j
      · simp only [c22MatchedFieldTaggedCoefficient, ite_eq_left h, map_one]
      · simp only [c22MatchedFieldTaggedCoefficient, ite_eq_right h, map_zero]
  | inr j =>
      rw [c22PhysicalProjective_fourierCoefficient, c22ActualPositiveEntry_crt]
      simp only [c22MatchedFieldTaggedCoefficient, map_mul, map_pow, map_neg, map_one,
        c22MatchedCyclotomic11Embedding_generator]

/-- Linear dependence of the tagged columns over the matched cyclotomic field. -/
@[expose] def C22MatchedFieldTaggedRelation (d : FourierTag22 → C22MatchedCyclotomic11) : Prop :=
  ∀ a : Fin 22, (∑ k : FourierTag22, c22MatchedFieldTaggedCoefficient k a * d k) = 0

private theorem c22_complex_tagged_probe (q : C22ProjectiveRoot)
    (d : FourierTag22 → ℂ) (a : Fin 22) :
    (∑ k : FourierTag22, d k • (c22PhysicalProjectiveDecone q).form k) (coordinateVector a) =
      ∑ k : FourierTag22, (c22PhysicalProjectiveDecone q).coefficient k a * d k := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ProjectiveDeconeData.coefficient, mul_comm]

/-- Map the exact coefficient equations back to actual form relations,
and conversely. No quotient or projection of the original tags. -/
theorem c22MatchedFieldTaggedRelation_iff_actual_map (q : C22ProjectiveRoot)
    (d : FourierTag22 → C22MatchedCyclotomic11) :
    C22MatchedFieldTaggedRelation d ↔
      (∑ k : FourierTag22, c22MatchedCyclotomic11Embedding q (d k) •
        (c22PhysicalProjectiveDecone q).form k) = 0 := by
  let e := c22MatchedCyclotomic11Embedding q
  let w : FourierTag22 → ℂ := fun k => e (d k)
  have hRow (a : Fin 22) :
      e (∑ k : FourierTag22, c22MatchedFieldTaggedCoefficient k a * d k) =
        ∑ k : FourierTag22, (c22PhysicalProjectiveDecone q).coefficient k a * w k := by
    simp only [e, w, map_sum, map_mul, c22MatchedFieldTaggedCoefficient_map]
  change C22MatchedFieldTaggedRelation d ↔
    (∑ k : FourierTag22, w k • (c22PhysicalProjectiveDecone q).form k) = 0
  constructor
  · intro h
    apply LinearMap.pi_ext
    intro a x
    have hSingle : (Pi.single a x : C22ProjectivePoint) = x • coordinateVector a := by
      funext b
      change (Pi.single a x : C22ProjectivePoint) b = x * coordinateVector a b
      by_cases hb : b = a
      · subst b
        rw [Pi.single_eq_same, coordinateVector_same, mul_one]
      · rw [Pi.single_eq_of_ne hb, coordinateVector_of_ne hb, mul_zero]
    have hAt : (∑ k : FourierTag22, w k • (c22PhysicalProjectiveDecone q).form k)
        (coordinateVector a) = 0 := by
      rw [c22_complex_tagged_probe, ← hRow a, h a, map_zero]
    simp only [hSingle, map_smul, hAt, smul_zero, LinearMap.zero_apply]
  · intro h a
    apply c22MatchedCyclotomic11Embedding_injective q
    change e (∑ k : FourierTag22, c22MatchedFieldTaggedCoefficient k a * d k) = e 0
    rw [hRow a, map_zero, ← c22_complex_tagged_probe, h, LinearMap.zero_apply]

private def c22_tag_measurement {F : Type*} [Field F] (B : FourierTag22 → Fin 22 → F) :
    Sum FourierTag22 (Fin 22) → FourierTag22 → F
  | .inl k, j => if j = k then 1 else 0
  | .inr a, j => B j a

private theorem c22_tag_measurement_identity {F : Type*} [Field F]
    (B : FourierTag22 → Fin 22 → F) (w : FourierTag22 → F) (k : FourierTag22) :
    (∑ j : FourierTag22, c22_tag_measurement B (.inl k) j * w j) = w k := by
  change (∑ j : FourierTag22, (if j = k then (1 : F) else 0) * w j) = w k
  calc
    _ = (if k = k then (1 : F) else 0) * w k := by
      refine Finset.sum_eq_single k ?_ ?_
      · intro j _ hj
        rw [ite_eq_right hj, zero_mul]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    _ = _ := by rw [ite_eq_left rfl, one_mul]

private theorem c22_matched_tag_measurement_map (q : C22ProjectiveRoot)
    (m : Sum FourierTag22 (Fin 22)) (j : FourierTag22) :
    c22MatchedCyclotomic11Embedding q (c22_tag_measurement c22MatchedFieldTaggedCoefficient m j) =
      c22_tag_measurement (c22PhysicalProjectiveDecone q).coefficient m j := by
  cases m with
  | inl k =>
      by_cases h : j = k
      · simp only [c22_tag_measurement, ite_eq_left h, map_one]
      · simp only [c22_tag_measurement, ite_eq_right h, map_zero]
  | inr a => exact c22MatchedFieldTaggedCoefficient_map q j a

/-- Preserve the exact zero pattern at every original tag while
descending the actual relation at this same q. -/
theorem c22Actual_matchedFieldTaggedRelation_exactSupport_descends (q : C22ProjectiveRoot)
    (d : FourierTag22 → ℂ)
    (h : (∑ k : FourierTag22, d k • (c22PhysicalProjectiveDecone q).form k) = 0) :
    ∃ w : FourierTag22 → C22MatchedCyclotomic11,
      C22MatchedFieldTaggedRelation w ∧ ∀ k : FourierTag22, w k = 0 ↔ d k = 0 := by
  let : Infinite C22MatchedCyclotomic11 := c22MatchedCyclotomic11_infinite
  let : Algebra C22MatchedCyclotomic11 ℂ := c22MatchedCyclotomic11ComplexAlgebra q
  have hMap (x : C22MatchedCyclotomic11) :
      algebraMap C22MatchedCyclotomic11 ℂ x = c22MatchedCyclotomic11Embedding q x := rfl
  obtain ⟨w, hw⟩ :=
    c22FiniteLinearRows_exactZeroPattern_descends
        (c22_tag_measurement c22MatchedFieldTaggedCoefficient) d
  have hwRow (m : Sum FourierTag22 (Fin 22)) :
      (∑ k : FourierTag22, c22_tag_measurement c22MatchedFieldTaggedCoefficient m k * w k) = 0 ↔
      (∑ k : FourierTag22,
        c22_tag_measurement (c22PhysicalProjectiveDecone q).coefficient m k * d k) = 0 := by
    simpa only [hMap, c22_matched_tag_measurement_map q] using hw m
  refine ⟨w, ?_, ?_⟩
  · intro a
    have hAt : (∑ k : FourierTag22, (c22PhysicalProjectiveDecone q).coefficient k a * d k) = 0 := by
      rw [← c22_complex_tagged_probe, h, LinearMap.zero_apply]
    exact (hwRow (.inr a)).2 hAt
  · intro k
    simpa only [c22_tag_measurement_identity] using hwRow (.inl k)

/-- Conditional on actual rank 20 at 11+11, two independent matched
cyclotomic directions have diagonal pivots on literal Fourier tags. -/
theorem c22Actual_exists_matchedField_rankTwentyTwoPivotDirections (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank20 : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    ∃ i j : Fin 22, i ≠ j ∧ Sum.inr i ∈ E ∧ Sum.inr j ∈ E ∧
      ∃ u v : FourierTag22 → C22MatchedCyclotomic11,
        C22MatchedFieldTaggedRelation u ∧ C22MatchedFieldTaggedRelation v ∧
        (∀ k : FourierTag22, k ∉ E → u k = 0 ∧ v k = 0) ∧
        u (Sum.inr i) ≠ 0 ∧ u (Sum.inr j) = 0 ∧
        v (Sum.inr i) = 0 ∧ v (Sum.inr j) ≠ 0 ∧
        c22LiteralTwoColumnMinor u v (Sum.inr i) (Sum.inr j) ≠ 0 ∧
        (∀ a b : C22MatchedCyclotomic11,
          (∀ k : FourierTag22, a * u k + b * v k = 0) → a = 0 ∧ b = 0) := by
  obtain ⟨i, j, hij, hiE, hjE, u₀, v₀, hOff, hu₀, hv₀, hui, huj, hvi, hvj⟩ :=
    c22Actual_exists_rankTwentyFourierPivotDirections q E hLeft hRight hRank20
  obtain ⟨u, hu, huRead⟩ := c22Actual_matchedFieldTaggedRelation_exactSupport_descends q u₀ hu₀
  obtain ⟨v, hv, hvRead⟩ := c22Actual_matchedFieldTaggedRelation_exactSupport_descends q v₀ hv₀
  have huI : u (Sum.inr i) ≠ 0 := fun h => hui ((huRead _).1 h)
  have huJ : u (Sum.inr j) = 0 := (huRead _).2 huj
  have hvI : v (Sum.inr i) = 0 := (hvRead _).2 hvi
  have hvJ : v (Sum.inr j) ≠ 0 := fun h => hvj ((hvRead _).1 h)
  refine ⟨i, j, hij, hiE, hjE, u, v, hu, hv, ?_, huI, huJ, hvI, hvJ, ?_, ?_⟩
  · intro k hk
    exact ⟨(huRead k).2 (hOff k hk).1, (hvRead k).2 (hOff k hk).2⟩
  · simpa only [c22LiteralTwoColumnMinor, hvI, zero_mul, sub_zero] using mul_ne_zero huI hvJ
  · intro a b hz
    have ha : a * u (Sum.inr i) = 0 := by simpa only [hvI, mul_zero, add_zero] using hz (Sum.inr i)
    have hb : b * v (Sum.inr j) = 0 := by simpa only [huJ, mul_zero, zero_add] using hz (Sum.inr j)
    exact ⟨(mul_eq_zero.mp ha).resolve_right huI, (mul_eq_zero.mp hb).resolve_right hvJ⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
