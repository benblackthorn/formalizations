module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 63 through 72 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part63 : Parents 6 twelve six.1 63 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 63 2)) ?_
  decide +kernel

private theorem part65 : Parents 6 twelve six.1 65 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 65 2)) ?_
  decide +kernel

private theorem part67 : Parents 6 twelve six.1 67 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 67 3)) ?_
  decide +kernel

private theorem part70 : Parents 6 twelve six.1 70 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 70 3)) ?_
  decide +kernel

theorem parentsSix063 : Parents 6 twelve six.1 63 10 :=
  ((part63.append part65).append part67).append part70

end ConductorDescent.Census24
