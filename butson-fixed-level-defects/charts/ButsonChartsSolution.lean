module

public import ButsonChartsDefinitions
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

-- Compare the functions before applying them to the seed. This keeps Lean
-- from expanding the matrix inverse and the cubic at each occurrence.
private theorem sameU : BHRamification.U = _root_.BHRamification.U := rfl

private theorem sameOmega : BHRamification.omega = _root_.BHRamification.omega := by
  funext z
  unfold BHRamification.omega _root_.BHRamification.omega
  rw [sameU]
  rfl

private theorem sameSide : BHRamification.side = _root_.BHRamification.side := rfl
private theorem sameSideTests : BHRamification.SideTests = _root_.BHRamification.SideTests := rfl
private theorem sameSideRegular : BHRamification.SideRegular = _root_.BHRamification.SideRegular := rfl

private theorem sameVertical : BHRamification.vertical = _root_.BHRamification.vertical := by
  funext z u
  unfold BHRamification.vertical _root_.BHRamification.vertical
  rw [sameU]
  rfl

private theorem sameAssemble : BHRamification.assemble = _root_.BHRamification.assemble := rfl

/-- Nondegeneracy and the transverse derivative at the order-six seed. -/
theorem tests_verified : BHGeometry.tests := by
  unfold BHGeometry.tests BHRamification.seedTests BHRamification.seedValues
    BHRamification.derivativeTest
  simp only [sameSide, sameSideTests, sameU, sameOmega]
  obtain ⟨a,b,c,d,_⟩ := BHRamification.germ_answer
  exact ⟨a,b,c,d⟩

/-- The entire local solution set, assuming the cited reconstruction implication. -/
theorem local_model_verified : BHGeometry.localModel := by
  unfold BHGeometry.localModel BHRamification.Reconstruction
  simp only [sameSideRegular, sameVertical, sameAssemble, sameU, sameOmega]
  exact BHRamification.germ_answer.2.2.2.2

end ButsonCharts
