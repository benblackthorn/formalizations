module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 34 through 41 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part34 : Parents 6 twelve six.1 34 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 34 3)) ?_
  decide +kernel

private theorem part37 : Parents 6 twelve six.1 37 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 37 2)) ?_
  decide +kernel

private theorem part39 : Parents 6 twelve six.1 39 1 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 39 1)) ?_
  decide +kernel

private theorem part40 : Parents 6 twelve six.1 40 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 40 2)) ?_
  decide +kernel

theorem parentsSix034 : Parents 6 twelve six.1 34 8 :=
  ((part34.append part37).append part39).append part40

end ConductorDescent.Census24
