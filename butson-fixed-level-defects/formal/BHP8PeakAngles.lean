module

public import BHP8PeakFubini
public import BHP8PeakFold
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

public section

/- Explicit one-factor coordinate laws. Rotation and circle coordinates
   are continuous on the named carriers, not formal moment variables. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory
open BHP8.Peak (avg rot)

/-- Real rotations of three-dimensional Euclidean space, with determinant one. -/
abbrev SO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- Squared half-angle sine extracted from a point of the unit circle. -/
@[expose] def circleCoord (z : Circle) : ℝ := (1 - (z : ℂ).re) / 2
/-- Squared half-angle sine extracted from the trace of a three-dimensional rotation. -/
@[expose] def spinCoord (x : SO3) : ℝ := (3 - x.val.trace) / 4

theorem circleCoord_cont : Continuous circleCoord := by
  have c : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtypeVal
  exact (continuous_const.sub (Complex.continuous_re.comp c)).div_const _

theorem spinCoord_cont : Continuous spinCoord := by
  have c : Continuous (fun x : SO3 => x.val) := continuous_subtypeVal
  exact (continuous_const.sub c.matrix_trace).div_const _

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {q : ℕ} [NeZero q]

section CircleSector

variable {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
    (ν : Measure Circle) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

end CircleSector

section SpinSector

variable {compact : CompactSpace SO3} {mSpin : MeasurableSpace SO3}
    [OpensMeasurableSpace SO3] [MeasurableMul SO3]
    (ν : Measure SO3) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

end SpinSector
end Butson.EightMoment.PeakBridge
end
