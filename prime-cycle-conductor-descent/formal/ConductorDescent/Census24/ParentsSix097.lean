module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 97 through 108 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part97 : Parents 6 twelve six.1 97 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 97 3)) ?_
  decide +kernel

private theorem part100 : Parents 6 twelve six.1 100 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 100 3)) ?_
  decide +kernel

private theorem part103 : Parents 6 twelve six.1 103 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 103 3)) ?_
  decide +kernel

private theorem part106 : Parents 6 twelve six.1 106 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 106 3)) ?_
  decide +kernel

theorem parentsSix097 : Parents 6 twelve six.1 97 12 :=
  ((part97.append part100).append part103).append part106

end ConductorDescent.Census24
