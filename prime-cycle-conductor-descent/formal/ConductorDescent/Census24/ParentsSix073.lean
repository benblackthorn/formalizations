module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 73 through 84 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part73 : Parents 6 twelve six.1 73 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 73 3)) ?_
  decide +kernel

private theorem part76 : Parents 6 twelve six.1 76 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 76 3)) ?_
  decide +kernel

private theorem part79 : Parents 6 twelve six.1 79 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 79 3)) ?_
  decide +kernel

private theorem part82 : Parents 6 twelve six.1 82 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 82 3)) ?_
  decide +kernel

theorem parentsSix073 : Parents 6 twelve six.1 73 12 :=
  ((part73.append part76).append part79).append part82

end ConductorDescent.Census24
