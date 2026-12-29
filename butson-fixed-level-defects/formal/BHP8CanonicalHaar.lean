module

import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Sets.Compacts

public section

/- The whole compact group has mass one. Use inversion for the right
   probability, not an unproved change of multiplication convention. -/
noncomputable section
namespace BHP8Eighth.Canonical
open MeasureTheory TopologicalSpace

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Left Haar measure normalized on the full compact group. -/
def left : Measure G := Measure.haarMeasure (⊤ : PositiveCompacts G)

theorem total : left G Set.univ = 1 := by
  simpa only [left,PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))

theorem left_prob : IsProbabilityMeasure (left G) := ⟨total G⟩

theorem left_invariant : Measure.IsMulLeftInvariant (left G) := by
  unfold left
  infer_instance

/-- Right Haar measure obtained by inversion of the normalized left measure. -/
def right : Measure G := (left G).inv

theorem right_prob : IsProbabilityMeasure (right G) := by
  constructor
  rw [right,Measure.inv_apply]
  simpa using total G

theorem right_invariant : Measure.IsMulRightInvariant (right G) := by
  let : Measure.IsMulLeftInvariant (left G) := left_invariant G
  unfold right
  infer_instance

end BHP8Eighth.Canonical
