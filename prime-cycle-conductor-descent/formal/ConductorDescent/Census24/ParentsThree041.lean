module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 41 through 48 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part41 : Parents 3 six reductionData.1 41 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 41 2)) ?_
  decide +kernel

private theorem part43 : Parents 3 six reductionData.1 43 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 43 2)) ?_
  decide +kernel

private theorem part45 : Parents 3 six reductionData.1 45 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 45 2)) ?_
  decide +kernel

private theorem part47 : Parents 3 six reductionData.1 47 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 47 2)) ?_
  decide +kernel

theorem parentsThree041 : Parents 3 six reductionData.1 41 8 :=
  ((part41.append part43).append part45).append part47

end ConductorDescent.Census24
