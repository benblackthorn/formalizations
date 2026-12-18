module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 129 through 139 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part129 : Parents 6 twelve six.1 129 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 129 3)) ?_
  decide +kernel

private theorem part132 : Parents 6 twelve six.1 132 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 132 2)) ?_
  decide +kernel

private theorem part134 : Parents 6 twelve six.1 134 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 134 3)) ?_
  decide +kernel

private theorem part137 : Parents 6 twelve six.1 137 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 137 3)) ?_
  decide +kernel

theorem parentsSix129 : Parents 6 twelve six.1 129 11 :=
  ((part129.append part132).append part134).append part137

end ConductorDescent.Census24
