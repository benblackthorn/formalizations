module

public import BHP12FamilyCompare

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Algebra.Order.Group

public section

/- Ordinary tensor powers, arbitrary five permutations, no D term.
   Difference = real minus rational. The all-zero word is admissible
   at every height, as is any other common ordered anchor. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
open Butson.ShiftChart.BaseComparison (exceptional)
open Filter Topology

/-- Absolute gap of the two full dimensions divided by the squared order of the tensor power. -/
@[expose] def familyGap (π : Family 5) (r : ℕ) : ℝ :=
  |(fullR π r : ℝ) - fullQ π r| / ((25:ℝ)^r)^2

theorem full_absolute (π : Family 5) :
    Tendsto (familyGap π) atTop (𝓝 (rate π)) := by
  have h := (signed π).abs
  have size (r : ℕ) : |((25:ℝ)^r)^2| = ((25:ℝ)^r)^2 := abs_of_nonneg (sq_nonneg _)
  simpa only [abs_div,size,abs_of_nonneg (compare_rate π).1] using! h

end Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
