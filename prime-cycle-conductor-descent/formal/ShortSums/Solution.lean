module

public import ConductorDescent.ShortSums.Descent
public import ConductorDescent.ShortSums.Moments
public import ConductorDescent.ShortSums.Overlaps
public import ConductorDescent.ShortSums.Ranges
public import ConductorDescent.ShortSums.Rows
public import ConductorDescent.ShortSums.Trace

/-!
# Short sums, signed rows and two cycles

The splitting ranges take the Lam–Leung hypothesis. The proof at the
two-cycle boundary does not need it. Only the final descent among these
statements takes the odd-order theorem as a hypothesis.
-/

public section

namespace ConductorDescent

universe u

/-- The support threshold and its three ranges. -/
theorem splitting_ranges_statement : SplittingRanges := splitting_ranges

/-- The mean over units and its bounds. -/
theorem trace_bounds_statement : TraceBounds := trace_bounds

/-- A missing occurrence in equal sums. -/
theorem missing_letter_statement : MissingLetter := missing_letter

/-- The two sums under each embedding. -/
theorem sum_energy_statement : SumEnergy.{u} := sum_energy

/-- Uniqueness of the phases giving signs. -/
theorem signed_sums_statement : SignedSums.{u} := signed_sums

/-- The two corrections to the row lengths. -/
theorem signed_lengths_statement : SignedLengths := signed_lengths

/-- The overlap forced by just one lag. -/
theorem two_overlaps_statement : TwoOverlaps.{u} := two_overlaps

/-- Reflection and translation in a quotient. -/
theorem two_time_moments_statement : TwoTimeMoments.{u} := two_time_moments

/-- Two cycles of any one prime length. -/
theorem two_cycle_descent_statement : TwoCycleDescent.{u} := two_cycle_descent

/-- Splitting at the least prime. -/
theorem boundary_splitting_statement : BoundarySplitting.{u} := boundary_splitting

end ConductorDescent
