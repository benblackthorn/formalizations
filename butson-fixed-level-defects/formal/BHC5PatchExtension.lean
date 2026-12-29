module

public import BHC5TranslatedGerm
public import BHC5RectifySlope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

public section

/-! The fallback to 0 is solely a measurable extension. Every assertion
about a local inverse, its derivative or a positive density concerns U. -/

noncomputable section
open Filter Set
open scoped Topology NNReal
namespace Butson.SheetMeasure.LocalVolume.Slice.Graph

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R] {K : Set R} {s : Slice V R K}
  (c : Graph s)

/-- Retain the parameter inside the domain and use zero outside. -/
def trim : V → V := c.U.indicator id

theorem trim_eq {x : V} (h : x ∈ c.U) : c.trim x = x :=
  Set.indicator_of_mem h id

theorem trim_inside (x : V) : c.trim x ∈ c.U := by
  by_cases h : x ∈ c.U
  · rw [c.trim_eq h]
    exact h
  rw [trim, Set.indicator_of_notMem h]
  exact c.zero

theorem trim_near {x : V} (h : x ∈ c.U) :
    ∀ᶠ y in 𝓝 x, c.trim y = y := by
  filter_upwards [c.op.mem_nhds h] with y hy
  exact c.trim_eq hy

theorem trim_cont {x : V} (h : x ∈ c.U) : ContinuousAt c.trim x := by
  change Tendsto c.trim (𝓝 x) (𝓝 (c.trim x))
  rw [c.trim_eq h]
  have near : c.trim =ᶠ[𝓝 x] id := c.trim_near h
  exact tendsto_id.congr' near.symm

theorem measurable_trim [MeasurableSpace V] [BorelSpace V]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : V → Y) (h : ∀ x ∈ c.U, ContinuousAt f x) :
    Measurable (fun y => f (c.trim y)) := by
  have mt : Measurable c.trim := measurable_id.indicator c.op.measurableSet
  refine measurable_of_isOpen fun A hA => ?_
  have openB : IsOpen (c.U ∩ f ⁻¹' A) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact inter_mem (c.op.mem_nhds hx.1) (h x hx.1 (hA.mem_nhds hx.2))
  have eq : (fun y => f (c.trim y)) ⁻¹' A = c.trim ⁻¹' (c.U ∩ f ⁻¹' A) := by
    ext x
    exact ⟨fun hx => ⟨c.trim_inside x, hx⟩, fun hx => hx.2⟩
  rw [eq]
  exact mt openB.measurableSet

/-- Absolute determinant of the inverse projected translation at the selected group point. -/
@[expose] def volumeFactor (x : V) : ℝ≥0 :=
  ⟨|(Ring.inverse (s.L (c.B x))).det|, abs_nonneg _⟩

variable [FiniteDimensional ℝ V] [CompleteSpace V] [FiniteDimensional ℝ R]

omit [FiniteDimensional ℝ V] [CompleteSpace V] [FiniteDimensional ℝ R] in
theorem volume_pos {x : V} (hx : x ∈ c.U) : 0 < c.volumeFactor x :=
  abs_pos.mpr (c.det_ne hx).2

theorem volume_cont {x : V} (hx : x ∈ c.U) : ContinuousAt c.volumeFactor x := by
  have a : Continuous (fun t : ℝ => (⟨|t|, abs_nonneg t⟩ : ℝ≥0)) :=
    continuous_id.abs.nonnegMk (fun t => abs_nonneg t)
  have d : ContinuousAt (fun y => (Ring.inverse (s.L (c.B y))).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (c.inverse_cont hx)
  exact a.continuousAt.comp d

end Butson.SheetMeasure.LocalVolume.Slice.Graph
end
