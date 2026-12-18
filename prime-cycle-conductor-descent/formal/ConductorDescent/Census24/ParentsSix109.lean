module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 109 through 118 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part109 : Parents 6 twelve six.1 109 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 109 3)) ?_
  decide +kernel

private theorem part112 : Parents 6 twelve six.1 112 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 112 3)) ?_
  decide +kernel

private theorem part115 : Parents 6 twelve six.1 115 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 115 2)) ?_
  decide +kernel

private theorem part117 : Parents 6 twelve six.1 117 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 117 2)) ?_
  decide +kernel

theorem parentsSix109 : Parents 6 twelve six.1 109 10 :=
  ((part109.append part112).append part115).append part117

end ConductorDescent.Census24
