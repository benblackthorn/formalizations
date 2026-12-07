-- Modified for the Hadamard counting supplement. See PROVENANCE.md for the edits.
-- Modified for the Hadamard counting supplement. The subtraction pushforward lemma omits the
-- Borel instance and uses measurable subtraction.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Absolute continuity of the difference map -/

@[expose] public section

namespace Commons.Analysis.Convolution

open MeasureTheory
open scoped ENNReal

/-- The product measure pushed forward by subtraction is absolutely continuous with respect to
the original measure.

Assume the normed additive group has a measure space structure and measurable
subtraction. If `volume` is s-finite and invariant under right translations, the preimage of
a `volume`-null set under `(x, y) ↦ x - y` is `volume.prod volume`-null. This lets us compose
a.e.-measurable functions with the difference map in convolution integrands. -/
theorem map_sub_prod_absolutelyContinuous {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [MeasurableSub₂ E] [SFinite (volume : Measure E)]
    [(volume : Measure E).IsAddRightInvariant] :
    (Measure.map (fun p : E × E => p.1 - p.2) (volume.prod (volume : Measure E))) ≪
      (volume : Measure E) := by
  -- It suffices to check measurable `volume`-null sets `N`, then pass to `toMeasurable`.
  intro s hs
  set N := toMeasurable (volume : Measure E) s with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hsub : s ⊆ N := subset_toMeasurable _ _
  have hN0 : (volume : Measure E) N = 0 := by
    rw [hN, measure_toMeasurable]; exact hs
  have hT : Measurable (fun p : E × E => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hNmap : (Measure.map (fun p : E × E => p.1 - p.2) (volume.prod (volume : Measure E))) N = 0 := by
    rw [Measure.map_apply hT hNm]
    -- Tonelli: compute the measure of the preimage by integrating the measures of the slices.
    rw [Measure.prod_apply_symm (hT hNm)]
    have : ∀ y : E, (volume : Measure E) ((fun x => (x, y)) ⁻¹' (fun p : E × E => p.1 - p.2) ⁻¹' N) = 0 := by
      intro y
      -- each slice `{x | x - y ∈ N}` is a translate of `N`, hence null.
      have hmap : Measure.map (fun x : E => x - y) (volume : Measure E) = volume := by
        have : (fun x : E => x - y) = (fun x => x + (-y)) := by funext x; simp [sub_eq_add_neg]
        rw [this, map_add_right_eq_self volume (-y)]
      have hslice : (fun x : E => x - y) ⁻¹' N =
          (fun x => (x, y)) ⁻¹' (fun p : E × E => p.1 - p.2) ⁻¹' N := rfl
      rw [← hslice]
      have hmeas : Measurable (fun x : E => x - y) := measurable_id.sub measurable_const
      rw [Measure.measure_preimage_of_map_eq_self hmap hmeas.aemeasurable hNm.nullMeasurableSet]
      exact hN0
    simp only [this, lintegral_zero]
  have h := calc (Measure.map (fun p : E × E => p.1 - p.2) (volume.prod (volume : Measure E))) s
      ≤ (Measure.map (fun p : E × E => p.1 - p.2) (volume.prod (volume : Measure E))) N :=
        measure_mono hsub
    _ = 0 := hNmap
  exact le_bot_iff.mp h

end Commons.Analysis.Convolution
