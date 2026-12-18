module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 65 through 72 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part65 : Parents 3 six reductionData.1 65 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 65 2)) ?_
  decide +kernel

private theorem part67 : Parents 3 six reductionData.1 67 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 67 2)) ?_
  decide +kernel

private theorem part69 : Parents 3 six reductionData.1 69 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 69 2)) ?_
  decide +kernel

private theorem part71 : Parents 3 six reductionData.1 71 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 71 2)) ?_
  decide +kernel

theorem parentsThree065 : Parents 3 six reductionData.1 65 8 :=
  ((part65.append part67).append part69).append part71

end ConductorDescent.Census24
