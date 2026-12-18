module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 7 through 16 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part7 : Parents 6 twelve six.1 7 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 7 2)) ?_
  decide +kernel

private theorem part9 : Parents 6 twelve six.1 9 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 9 2)) ?_
  decide +kernel

private theorem part11 : Parents 6 twelve six.1 11 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 11 3)) ?_
  decide +kernel

private theorem part14 : Parents 6 twelve six.1 14 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 14 3)) ?_
  decide +kernel

theorem parentsSix007 : Parents 6 twelve six.1 7 10 :=
  ((part7.append part9).append part11).append part14

end ConductorDescent.Census24
