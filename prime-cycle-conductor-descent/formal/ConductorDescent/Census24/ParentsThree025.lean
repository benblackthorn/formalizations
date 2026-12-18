module

public import ConductorDescent.Census24.LayerSix

/-!
# Active parents 25 through 32 at three columns
-/

public section

namespace ConductorDescent.Census24

private theorem part25 : Parents 3 six reductionData.1 25 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 25 2)) ?_
  decide +kernel

private theorem part27 : Parents 3 six reductionData.1 27 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 27 2)) ?_
  decide +kernel

private theorem part29 : Parents 3 six reductionData.1 29 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 29 2)) ?_
  decide +kernel

private theorem part31 : Parents 3 six reductionData.1 31 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 3
    (delta% reductionData).1 31 2)) ?_
  decide +kernel

theorem parentsThree025 : Parents 3 six reductionData.1 25 8 :=
  ((part25.append part27).append part29).append part31

end ConductorDescent.Census24
