module

public import BHGeometricResults
public import BHChartProjectionOpeningStatement
public import BHRowChartStatement
public import BHSeedGermStatement
import BHRowChart
import BHChartProjectionSolution
import BHStraightSolution
import BHKarlssonSolution
import BHSeedGermSolution

public section

namespace ButsonCharts

/-- Both ranks, the coordinate projection and the exact span of straight velocities. -/
theorem tangent_verified : BHGeometry.tangent :=
  ⟨BHChartProjection.opening_answer, BHChartProjection.answer, BHStraight.answer⟩

/-- The two charts span the tangent and a single chart works along all outer rows. -/
theorem families_verified : BHGeometry.families :=
  ⟨BHKarlsson.answer, BHRowChart.of_seed_results BHKarlsson.answer BHStraight.answer⟩

/-- Nondegeneracy and the transverse derivative at the order-six seed. -/
theorem tests_verified : BHGeometry.tests := by
  obtain ⟨a,b,c,d,_⟩ := BHRamification.germ_answer
  exact ⟨a,b,c,d⟩

/-- The entire local solution set, assuming the cited reconstruction implication. -/
theorem local_model_verified : BHGeometry.localModel :=
  BHRamification.germ_answer.2.2.2.2

end ButsonCharts
