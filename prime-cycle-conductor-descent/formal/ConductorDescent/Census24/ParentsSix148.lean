module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Last active parent at six columns
-/

public section

namespace ConductorDescent.Census24

theorem parentsSix148 : Parents 6 twelve six.1 148 1 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 148 1)) ?_
  decide +kernel

end ConductorDescent.Census24
