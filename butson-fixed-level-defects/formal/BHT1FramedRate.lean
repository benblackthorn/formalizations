module

public import BHT1PairedEnergy
public import BHC5AmbientChart
public import BHC5TracePeak
public import BHT1FamilyGauge
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import BHT1PeakTail
import BHT1StrictPeak
import BHT1PairedUnit
import BHC5RadialLimit
import BHC5Dilation
import BHC5GaugeLimit
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

/- The missing geometric object is a translated local chart of the
   physical group in a frame orthonormal for the paired HS derivative.
   Its local Haar density and the rank asymptotic are NOT input fields. -/
namespace Butson.TensorScale.Local

open Filter MeasureTheory
open scoped Topology
open Butson.SheetMeasure

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace G] [MeasurableSpace G]

/-- Local coordinates with the paired differential normalized in Hilbert–Schmidt norm. -/
structure Frame (A : G →* Matrix ι ι ℂ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] where
  /-- Coordinates near the identity compatible with translation. -/
  chart : LocalVolume.Chart V G
  /-- Real-linear differentials of individual representation entries. -/
  X : ι → ι → V →L[ℝ] ℂ
  /-- Each prescribed differential is realized in the chosen chart at zero. -/
  entry : ∀ i j, HasFDerivAt (fun y => A (chart.ψ y) i j) (X i j) 0
  /-- The squared norm of the paired derivative agrees with the parameter norm squared. -/
  normal : ∀ v, energy (chartLinear (pairedJet X) v) = ‖v‖^2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] {A : G →* Matrix ι ι ℂ}

variable [Nonempty ι] [FiniteDimensional ℝ V] [ProperSpace V] [BorelSpace V]
  [CompactSpace G] [T2Space G] [OpensMeasurableSpace G] [ContinuousMul G]
  [MeasurableMul₂ G] [MeasurableMul G] [MeasurableInv G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsOpenPosMeasure μ]

include μ in
theorem paired_rate (F : Frame A V) (ca : ∀ i j, Continuous fun g => A g i j)
    (unit : ∀ g, A g ∈ unitary (Matrix ι ι ℂ))
    (fixed : ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ g, (A g).mulVec v = v)
    (faithful : Function.Injective A) :
    ∃ b : ℝ, 0 < b ∧ Law (half (Module.finrank ℝ V)) (normalizedRank (pairAction A)) b := by
  let P := pairAction A
  let U := fun y => P (F.chart.ψ y)
  have cp := pair_continuous A ca
  have cf : Continuous (traceValue P) := trace_continuous P cp
  have strict : ∀ g, g ≠ 1 → ‖traceValue P g‖ < 1 := by
    intro g ng
    have h := Index.strict_peak A unit fixed faithful g
    change ‖traceValue (pairAction A) g‖ < 1
    rw [pair_trace,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)]
    exact lt_of_le_of_ne h.1 (fun e => ng (h.2.mp e))
  obtain ⟨J,mj,cj,hj,θ,ht,pull⟩ := F.chart.signed μ
    (MonoidHom.id G) continuous_id (fun _ _ h => h) measurable_id
    (a := traceValue P) cf.measurable U (fun _ _ => rfl)
  have base : U 0 = 1 := by change P (F.chart.ψ 0) = 1; rw [F.chart.base,map_one]
  have germ : ∀ᶠ y in 𝓝 (0 : V), U y * (U y).conjTranspose = 1 ∧
      (U y).det ∈ ({1,-1} : Set ℂ) := by
    refine Eventually.of_forall fun y => ?_
    have h := paired_unit A (F.chart.ψ y) (unit _)
    exact ⟨h.1,Or.inl h.2⟩
  have ma : Measurable (fun y => meanTrace (U y)) := cf.measurable.comp F.chart.meas
  have hd : 0 < (Fintype.card (ι × ι) : ℝ) :=
    by exact_mod_cast (Fintype.card_pos (α := ι × ι))
  have hb : 0 < 1 / (2 * (Fintype.card (ι × ι) : ℝ)) := by positivity
  obtain ⟨δ,hδ,rad⟩ := radial_limit U base (pairedJet F.X)
    (paired_diff A F.chart.ψ F.chart.base F.X F.entry) ma germ hb
    (curvature_of_frame F.X F.normal) J mj cj hj
  let ρ := min θ δ
  have hp : 0 < ρ := lt_min ht hδ
  obtain ⟨Ω,op,live,loc⟩ := pull ρ hp (min_le_left _ _)
  obtain ⟨lim,pos⟩ := rad ρ hp (min_le_right _ _) radialTime radialTime_shrinks
    ((eventually_gt_atTop (0 : ℕ)).mono fun r hr => radialTime_scale r hr)
  have scaled := unscale_limit U J ρ lim
  have mp : Measure.map (MonoidHom.id G) μ = μ := Measure.map_id
  rw [mp] at loc
  refine ⟨_,pos,local_to_rank μ cf strict (normalizedRank P)
    (rank_integral μ P cp) op live (Module.finrank ℝ V) ?_⟩
  simp only [← loc, Butson.SheetMeasure.average_eq_integral] at scaled
  exact scaled

end Butson.TensorScale.Local
