module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Group.Measure


public section

/-! Normalize on the entire group, not on a distinguished coordinate
ball or a connected component. The two permutations of variables used
in the chart computation then preserve this actual probability. -/

noncomputable section
open MeasureTheory TopologicalSpace
namespace Butson.SheetMeasure.LocalVolume

variable (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Haar measure normalized using the whole compact group. -/
abbrev uniform : Measure G :=
  Measure.haarMeasure (⊤ : PositiveCompacts G)

omit [T2Space G] in
theorem probability : IsProbabilityMeasure (uniform G) := by
  constructor
  simpa only [PositiveCompacts.coe_top, uniform] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))

omit [T2Space G] in
theorem left : Measure.IsMulLeftInvariant (uniform G) := by
  unfold uniform
  infer_instance

omit [T2Space G] in
theorem positive : Measure.IsOpenPosMeasure (uniform G) := by
  unfold uniform
  infer_instance

variable [MeasurableMul₂ G] [MeasurableMul G] [MeasurableInv G]

end Butson.SheetMeasure.LocalVolume
end
