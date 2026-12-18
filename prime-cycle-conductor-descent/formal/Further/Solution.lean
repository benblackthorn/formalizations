module

public import ConductorDescent.Statements.EqualConductors
public import ConductorDescent.Statements.OrderFortyFour
public import ConductorDescent.Further.Family.Final
public import ConductorDescent.Further.Sharp
public import ConductorDescent.Statements.FurtherBounds
public import ConductorDescent.Further.AtFortyFour.Equality
public import ConductorDescent.Further.Bounds
public import ConductorDescent.Further.FortyFour
public import ConductorDescent.Further.Matrix.Bound
public import ConductorDescent.Further.Range.Final

/-!
# Further results

The larger range, comparison bounds, monomial families, fixed cycle
counts and both conductor statements at length forty-four.
-/

public section

namespace ConductorDescent

universe u

theorem five_cycles_in_range_statement : FiveCyclesInRange := five_cycles_in_range

theorem primary_slack_statement : PrimarySlack := primary_slack

theorem capacity_bound_statement : CapacityBound := capacity_bound

theorem primary_range_descent_statement : PrimaryRangeDescent.{u} := primary_range_descent

theorem comparison_torsion_statement : ComparisonTorsion := comparison_torsion

theorem sharp_comparison_bound_statement : SharpComparisonBound := sharp_comparison_bound

theorem four_slot_primes_statement : FourSlotPrimes := four_slot_primes

theorem primary_family_bound_statement : PrimaryFamilyBound.{u} := primary_family_bound

theorem fixed_cycle_existence_statement : FixedCycleExistence.{u} := fixed_cycle_existence

theorem row_at_forty_four_statement : RowAtFortyFour.{u} := row_at_forty_four

theorem equal_conductors_at_forty_four_statement : EqualConductorsAtFortyFour.{u} :=
  equal_conductors_at_forty_four

end ConductorDescent
