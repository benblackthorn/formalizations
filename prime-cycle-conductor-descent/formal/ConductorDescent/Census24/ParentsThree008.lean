module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 8 through 15 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part8 : Parents 3 six reductionData.1 8 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 8 2)) ?_
  decide +kernel

private theorem part10 : Parents 3 six reductionData.1 10 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 10 2)) ?_
  decide +kernel

private theorem part12 : Parents 3 six reductionData.1 12 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 12 2)) ?_
  decide +kernel

private theorem part14 : Parents 3 six reductionData.1 14 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 14 2)) ?_
  decide +kernel

theorem parentsThree008 : Parents 3 six reductionData.1 8 8 :=
  ((part8.append part10).append part12).append part14

end ConductorDescent.Census24
