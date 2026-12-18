module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 33 through 40 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part33 : Parents 3 six reductionData.1 33 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 33 2)) ?_
  decide +kernel

private theorem part35 : Parents 3 six reductionData.1 35 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 35 2)) ?_
  decide +kernel

private theorem part37 : Parents 3 six reductionData.1 37 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 37 2)) ?_
  decide +kernel

private theorem part39 : Parents 3 six reductionData.1 39 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 39 2)) ?_
  decide +kernel

theorem parentsThree033 : Parents 3 six reductionData.1 33 8 :=
  ((part33.append part35).append part37).append part39

end ConductorDescent.Census24
