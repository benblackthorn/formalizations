/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Densities with constant periodization

`periodMass K g y = ∑_{k ∈ K} g(k + y)` is the periodization of `g ≥ 0` over a countable
subgroup `K`. Suppose a measurable density `w` has constant periodization `c` and `ν` is
translation invariant. The image of `ν.withDensity w` modulo `K` is `c` times the image of
`ν` restricted to a fundamental domain. If the domain is measurable, this image measure
is translation invariant. If the periodization of `g` is positive and finite everywhere,
dividing `g` by its periodization gives periodization one.
-/

public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]
variable (K : AddSubgroup E) [Countable K] (ν : Measure E) [ν.IsAddLeftInvariant]
  (F : Set E) (hF : IsAddFundamentalDomain K F ν)

include hF

/-- If a measurable density `w` has constant periodization `c`, the image of
`ν.withDensity w` modulo `K` is `c` times the image of `ν` restricted to the fundamental
domain `F`. -/
theorem quotient_map_of_constant_periodization
    (w : E → ℝ≥0∞) (hw : Measurable w) (c : ℝ≥0∞)
    (hc : ∀ y, (∑' k : K, w ((k:E) + y)) = c) :
    Measure.map ((↑) : E → E ⧸ K) (ν.withDensity w) =
      c • Measure.map ((↑) : E → E ⧸ K) (ν.restrict F) := by
  let π : E → E ⧸ K := (↑)
  have hπ : Measurable π := QuotientAddGroup.measurable_coe
  have hk (k : K) (y : E) : π ((k:E)+y) = π y := by
    change ((↑((k:E)+y) : E ⧸ K)) = ↑y
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr k.2, zero_add]
  ext A hA
  let S := π ⁻¹' A
  have hS : MeasurableSet S := hπ hA
  have hinv (k : K) (y : E) : ((k:E)+y) ∈ S ↔ y ∈ S := by simp only [S, mem_preimage, hk]
  change Measure.map π (ν.withDensity w) A = (c • Measure.map π (ν.restrict F)) A
  rw [map_apply hπ hA, withDensity_apply w hS, smul_apply, map_apply hπ hA]
  change ∫⁻ y in S, w y ∂ν = c * (ν.restrict F) S
  rw [← lintegral_indicator hS, hF.lintegral_eq_tsum'']
  change ∑' k : K, (∫⁻ y in F, S.indicator w ((k:E)+y) ∂ν) = _
  rw [← lintegral_tsum (μ := ν.restrict F) (f := fun (k : K) (y : E) => S.indicator w ((k:E)+y))
    (fun k : K => ((hw.indicator hS).comp (measurable_const_add (k:E))).aemeasurable)]
  have hpoint (y : E) : (∑' k : K, S.indicator w ((k:E)+y)) = S.indicator (fun _ => c) y := by
    classical
    by_cases hy : y ∈ S
    · simpa only [indicator_of_mem hy, indicator_of_mem ((hinv _ _).mpr hy)] using hc y
    · simp only [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (fun h => hy ((hinv _ _).mp h)), tsum_zero]
  simp_rw [hpoint]
  rw [lintegral_indicator hS, setLIntegral_const, Measure.restrict_apply hS]

/-- The image modulo `K` of `ν` restricted to a measurable fundamental domain is invariant
under translation. -/
theorem uniform_quotient_of_fundamental_domain (hmF : MeasurableSet F) :
    (Measure.map ((↑) : E → E ⧸ K) (ν.restrict F)).IsAddLeftInvariant := by
  let π : E → E ⧸ K := (↑)
  have hπ : Measurable π := QuotientAddGroup.measurable_coe
  constructor
  intro q
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective q
  let T : E ⧸ K → E ⧸ K := fun z => π y + z
  have hT : Measurable T := QuotientAddGroup.measurable_from_quotient.mpr
    (hπ.comp (measurable_const_add y))
  let f : E → E := (y+·)
  have hmf := measurable_const_add y
  have he := (MeasurableEquiv.addLeft y).measurableEmbedding
  have hF' : IsAddFundamentalDomain K (f '' F) ν := hF.vadd_of_comm y
  have hpres := measurePreserving_add_left ν y
  ext A hA
  let S := π ⁻¹' A
  have hS : MeasurableSet S := hπ hA
  have hinv (k : K) : (fun x:E => k +ᵥ x) ⁻¹' S = S := by
    ext x
    change ((↑((k:E)+x) : E ⧸ K)) ∈ A ↔ (x:E ⧸ K) ∈ A
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr k.2, zero_add]
  change Measure.map T (Measure.map π (ν.restrict F)) A = Measure.map π (ν.restrict F) A
  rw [map_apply hT hA, map_apply hπ (hT hA), map_apply hπ hA]
  change (ν.restrict F) (f ⁻¹' S) = (ν.restrict F) S
  rw [restrict_apply (hmf hS), restrict_apply hS]
  calc
    ν ((f ⁻¹' S) ∩ F) = ν (f ⁻¹' (S ∩ f '' F)) := by
      rw [preimage_inter, preimage_image_eq _ (add_right_injective y)]
    _ = ν (S ∩ f '' F) := hpres.measure_preimage
      ((hS.inter (he.measurableSet_image.mpr hmF)).nullMeasurableSet)
    _ = ν (S ∩ F) := hF'.measure_set_eq hF hS hinv

/-- If `w` is measurable with constant periodization and `F` is a measurable fundamental
domain, the image of `ν.withDensity w` modulo `K` is invariant under translation. -/
theorem uniform_quotient_of_constant_periodization (hmF : MeasurableSet F)
    (w : E → ℝ≥0∞) (hw : Measurable w) (c : ℝ≥0∞)
    (hc : ∀ y, (∑' k : K, w ((k:E)+y)) = c) :
    (Measure.map ((↑) : E → E ⧸ K) (ν.withDensity w)).IsAddLeftInvariant := by
  rw [quotient_map_of_constant_periodization K ν F hF w hw c hc]
  have hi := uniform_quotient_of_fundamental_domain K ν F hF hmF
  constructor
  intro q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  have ht : Measurable (fun z : E ⧸ K => (↑y : E ⧸ K) + z) :=
    QuotientAddGroup.measurable_from_quotient.mpr
      (QuotientAddGroup.measurable_coe.comp (measurable_const_add y))
  rw [Measure.map_smul c, hi.map_add_left_eq_self]
  exact ht.aemeasurable

omit hF

/-- The periodization `∑_{k ∈ K} g(k + y)` of `g` over `K`. -/
@[expose]
def periodMass (g : E → ℝ≥0∞) (y : E) : ℝ≥0∞ := ∑' k : K, g ((k:E)+y)

omit [MeasurableSpace E] [BorelSpace E] [Countable K] in
lemma periodMass_translate (g : E → ℝ≥0∞) (k : K) (y : E) :
    periodMass K g ((k:E)+y) = periodMass K g y := by
  have h := (Equiv.addRight k).tsum_eq (fun a:K => g ((a:E)+y))
  change (∑' a:K, g ((↑(a+k):E)+y)) = ∑' a:K, g ((a:E)+y) at h
  simpa only [periodMass, AddSubgroup.coe_add, add_assoc] using h

lemma measurable_periodMass {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable (periodMass K g) :=
  Measurable.tsum (fun k:K => hg.comp (measurable_const_add (k:E)))

omit [MeasurableSpace E] [BorelSpace E] [Countable K] in
/-- If the periodization of `g` is positive and finite everywhere, `g` divided by its
periodization has periodization one. -/
theorem normalized_periodizes_to_one (g : E → ℝ≥0∞)
    (hpos : ∀ y, periodMass K g y ≠ 0) (hfin : ∀ y, periodMass K g y ≠ ⊤) (y : E) :
    (∑' k : K, g ((k:E)+y)/periodMass K g ((k:E)+y)) = 1 := by
  simp only [periodMass_translate K g, div_eq_mul_inv, ENNReal.tsum_mul_right]
  change periodMass K g y * (periodMass K g y)⁻¹ = 1
  exact ENNReal.mul_inv_cancel (hpos _) (hfin _)

include hF

end HadamardCount.LatticePoints
