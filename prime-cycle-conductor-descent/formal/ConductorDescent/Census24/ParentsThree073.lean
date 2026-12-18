module

public import ConductorDescent.Census24.LayerSix

/-!
# Last active parent at three columns
-/

public section

namespace ConductorDescent.Census24

theorem parentsThree073 : Parents 3 six reductionData.1 73 1 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 73 1)) ?_
  decide +kernel

end ConductorDescent.Census24
