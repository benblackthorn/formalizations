module

public import BHC5CompactSeed
public import BHC5OrdinaryTrace
public import BHC5GaugeLimit

import BHC5AmbientChart
import BHC5NormalizedHaar
import BHT1HaarRanks
import BHT1PeakTail
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Group.Arithmetic

public section

noncomputable section
open Filter MeasureTheory BHP3Rect BHT4Block.Physical
open scoped Topology Matrix.Norms.Operator
namespace Butson.SheetMeasure.LocalVolume.Hilbert

open Butson.TensorScale
  (Law half normalizedRank traceValue trace_continuous rank_integral)

theorem full_second : SecondCountableTopology Full := by
  let : SecondCountableTopology Space := by
    change SecondCountableTopology (Site → Site → ℂ)
    infer_instance
  exact TopologicalSpace.secondCountableTopology_induced Full Space Subtype.val

/- The signed trace is not replaced by its absolute value. The full
   group carries Haar probability; the chart is only near the identity. -/
public theorem one_seed (H : Subgroup Full) (hc : IsClosed (carrier H)) (hu : Regular H) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun r : ℕ =>
      weight (Module.finrank ℝ (axes H)) r *
        ((Moments.ordinary (phaseRep.comp H.subtype) r : ℝ) / (100 : ℝ)^r)) atTop (𝓝 a) := by
  let : CompactSpace H := seed_compact hc hu
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace (Model H) := borel (Model H)
  let : BorelSpace (Model H) := ⟨rfl⟩
  let : SecondCountableTopology Full := full_second
  let : SecondCountableTopology H :=
    TopologicalSpace.secondCountableTopology_induced H Full Subtype.val
  let : MeasurableMul₂ H := ⟨continuous_mul.measurable⟩
  let : MeasurableMul H :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable,
      fun _ => (continuous_id.mul continuous_const).measurable⟩
  let : MeasurableInv H := ⟨continuous_inv.measurable⟩
  let := probability H
  let := left H
  let := positive H
  let A : H →* Space := phaseRep.comp H.subtype
  have cp : ∀ i j, Continuous fun g => A g i j :=
    fun i j => (ca i j).comp continuous_subtypeVal
  have cf : Continuous (traceValue A) := trace_continuous A cp
  have strict : ∀ g, g ≠ 1 → ‖traceValue A g‖ < 1 := by
    intro g ng
    have h := hu _ g.property
    refine lt_of_not_ge (fun large => ng ?_)
    exact Subtype.ext (faithful g.val (identity_at_peak (A g) h.1 marker_ne h.2.1 large))
  obtain ⟨chart, _, diff⟩ := local_chart H hc
  let U := fun y => A (chart.ψ y)
  obtain ⟨J,mj,cj,hj,θ,ht,pull⟩ := chart.signed (uniform H)
    (MonoidHom.id H) continuous_id (fun _ _ h => h) measurable_id
    (a := traceValue A) cf.measurable U (fun _ _ => rfl)
  have base : U 0 = 1 := by change A (chart.ψ 0) = 1; rw [chart.base,map_one]
  have germ : ∀ᶠ y in 𝓝 (0 : Model H), U y * (U y).conjTranspose = 1 ∧
      (U y).det ∈ ({1,-1} : Set ℂ) :=
    Eventually.of_forall fun y =>
      ⟨(hu _ (chart.ψ y).property).1, (hu _ (chart.ψ y).property).2.2⟩
  have ma : Measurable (fun y => meanTrace (U y)) := cf.measurable.comp chart.meas
  obtain ⟨δ,hδ,rad⟩ := radial_limit U base (velocity H) diff ma germ
    (show (0 : ℝ) < 1 / 200 by norm_num) (curvature_exact H) J mj cj hj
  let ρ := min θ δ
  have hp : 0 < ρ := lt_min ht hδ
  obtain ⟨Ω,op,live,loc⟩ := pull ρ hp (min_le_left _ _)
  obtain ⟨lim,pos⟩ := rad ρ hp (min_le_right _ _) radialTime radialTime_shrinks
    ((eventually_gt_atTop (0 : ℕ)).mono fun r hr => radialTime_scale r hr)
  have scaled := unscale_limit U J ρ lim
  have mp : Measure.map (MonoidHom.id H) (uniform H) = uniform H := Measure.map_id
  rw [mp] at loc
  simp only [← loc, average_eq_integral] at scaled
  have law := Butson.TensorScale.Local.local_to_rank (uniform H) cf strict
    (normalizedRank A) (rank_integral (uniform H) A cp) op live
    (Module.finrank ℝ (Model H)) scaled
  rw [real_dimension H] at law pos
  refine ⟨_,pos,?_⟩
  simpa only [Law, half, normalizedRank, weight, A,
    show Fintype.card Site = 100 by decide, Nat.cast_ofNat] using law

theorem signed_seeds (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    (∃ a : ℝ, 0 < a ∧ Tendsto (fun r : ℕ =>
      weight (Module.finrank ℝ (axes (C ζ hζ))) r *
        ((Moments.ordinary (phaseRep.comp (C ζ hζ).subtype) r : ℝ) / (100 : ℝ)^r))
        atTop (𝓝 a)) ∧
    (∃ b : ℝ, 0 < b ∧ Tendsto (fun r : ℕ =>
      weight (Module.finrank ℝ (axes (G ζ hζ))) r *
        ((Moments.ordinary (phaseRep.comp (G ζ hζ).subtype) r : ℝ) / (100 : ℝ)^r))
        atTop (𝓝 b)) :=
  ⟨one_seed (C ζ hζ) (closed_image (Subgroup.closure ({gen ζ hζ 1} : Set Full)))
     (regular_C ζ hζ),
   one_seed (G ζ hζ) (closed_image (Subgroup.closure (Set.range (gen ζ hζ))))
     (regular_G ζ hζ)⟩

end Butson.SheetMeasure.LocalVolume.Hilbert
end
