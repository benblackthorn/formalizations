module

public import BHSeedGermStatement
import BHRamificationSeedSolution
import BHRamificationSolution
import BHSeedRoots
import BHSeedDerivative
import BHWholeGerm
import BHChartProjectionSolution

public section
noncomputable section

namespace BHRamification

open Eighth

/-- The displayed seed passes the numerical tests and the angles give
a chart for all solutions assuming the stated reconstruction input. -/
theorem germ_answer : germClaim := by
  obtain ⟨a,b,c,d,e,f,g,h,k⟩ := frameAnswer
    (funext fun j => (horizontalRoots j).2.2.2)
    (funext fun j => (verticalRoots j).2.2.2)
  obtain ⟨dh,dv,ch,cv⟩ := leading_guards
  have r : seedTests :=
    ⟨a,b,c,g,⟨products.1.1, products.1.2, dh, ch, fun j => (horizontalRoots j).1,
      fun j => (horizontalRoots j).2.1, h⟩,
      ⟨products.2.1, products.2.2, dv, cv, fun j => (verticalRoots j).1,
        fun j => (verticalRoots j).2.1, k⟩⟩
  have v : seedValues :=
    ⟨d,e,f,horizontalDelta,verticalDelta,horizontalLeading,verticalLeading,
      fun j => (horizontalRoots j).2.2.1, fun j => (verticalRoots j).2.2.1,seedQuadratic⟩
  refine ⟨r,v,derivative,disc_derivative,?_⟩
  intro recovers
  obtain ⟨map, _⟩ := BHChartProjection.answer.2.1
  exact BHWholeGerm.of_family (BHWholeGerm.tangent_count_of_coordinates map)
    (answer recovers r derivative)

end BHRamification
end
