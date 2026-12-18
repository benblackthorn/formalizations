module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 57 through 64 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part57 : Parents 3 six reductionData.1 57 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 57 2)) ?_
  decide +kernel

private theorem part59 : Parents 3 six reductionData.1 59 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 59 2)) ?_
  decide +kernel

private theorem part61 : Parents 3 six reductionData.1 61 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 61 2)) ?_
  decide +kernel

private theorem part63 : Parents 3 six reductionData.1 63 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 63 2)) ?_
  decide +kernel

theorem parentsThree057 : Parents 3 six reductionData.1 57 8 :=
  ((part57.append part59).append part61).append part63

end ConductorDescent.Census24
