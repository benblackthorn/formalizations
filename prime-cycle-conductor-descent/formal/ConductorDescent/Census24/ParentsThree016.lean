module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 16 through 24 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part16 : Parents 3 six reductionData.1 16 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 16 3)) ?_
  decide +kernel

private theorem part19 : Parents 3 six reductionData.1 19 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 19 2)) ?_
  decide +kernel

private theorem part21 : Parents 3 six reductionData.1 21 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 21 2)) ?_
  decide +kernel

private theorem part23 : Parents 3 six reductionData.1 23 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 23 2)) ?_
  decide +kernel

theorem parentsThree016 : Parents 3 six reductionData.1 16 9 :=
  ((part16.append part19).append part21).append part23

end ConductorDescent.Census24
