module

public import BHChartProjectionOpeningStatement

import BHChartProjectionCoordinates
import BHChartProjectionRanks
import BHChartProjectionStacked

public section

namespace BHChartProjection

/-- The four printed coordinates give a real linear isomorphism, and the
    complementary doubled system has full column rank over the rationals. -/
theorem answer : claim := by
  refine ⟨mem_tangent, ⟨LinearEquiv.ofBijective coordinates coordinates_bijective,
    fun _ _ => rfl⟩, ?_, reduced_rank⟩
  decide +kernel

/-- The full rational ranks and the opening third-row example. -/
theorem opening_answer : opening := ⟨full_rank, stacked_rank, third_row⟩

end BHChartProjection
