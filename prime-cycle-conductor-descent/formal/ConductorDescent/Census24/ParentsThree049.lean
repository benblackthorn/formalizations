module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 49 through 56 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part49 : Parents 3 six reductionData.1 49 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 49 2)) ?_
  decide +kernel

private theorem part51 : Parents 3 six reductionData.1 51 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 51 2)) ?_
  decide +kernel

private theorem part53 : Parents 3 six reductionData.1 53 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 53 2)) ?_
  decide +kernel

private theorem part55 : Parents 3 six reductionData.1 55 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 55 2)) ?_
  decide +kernel

theorem parentsThree049 : Parents 3 six reductionData.1 49 8 :=
  ((part49.append part51).append part53).append part55

end ConductorDescent.Census24
