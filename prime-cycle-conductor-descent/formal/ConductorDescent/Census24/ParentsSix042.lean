module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 42 through 52 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part42 : Parents 6 twelve six.1 42 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 42 3)) ?_
  decide +kernel

private theorem part45 : Parents 6 twelve six.1 45 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 45 3)) ?_
  decide +kernel

private theorem part48 : Parents 6 twelve six.1 48 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 48 3)) ?_
  decide +kernel

private theorem part51 : Parents 6 twelve six.1 51 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 51 2)) ?_
  decide +kernel

theorem parentsSix042 : Parents 6 twelve six.1 42 11 :=
  ((part42.append part45).append part48).append part51

end ConductorDescent.Census24
