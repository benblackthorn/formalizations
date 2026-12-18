module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 0 through 7 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part0 : Parents 3 six reductionData.1 0 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 0 2)) ?_
  decide +kernel

private theorem part2 : Parents 3 six reductionData.1 2 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 2 2)) ?_
  decide +kernel

private theorem part4 : Parents 3 six reductionData.1 4 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 4 2)) ?_
  decide +kernel

private theorem part6 : Parents 3 six reductionData.1 6 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 6 2)) ?_
  decide +kernel

theorem parentsThree000 : Parents 3 six reductionData.1 0 8 :=
  ((part0.append part2).append part4).append part6

end ConductorDescent.Census24
