module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 24 through 33 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part24 : Parents 6 twelve six.1 24 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 24 2)) ?_
  decide +kernel

private theorem part26 : Parents 6 twelve six.1 26 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 26 2)) ?_
  decide +kernel

private theorem part28 : Parents 6 twelve six.1 28 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 28 3)) ?_
  decide +kernel

private theorem part31 : Parents 6 twelve six.1 31 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 31 3)) ?_
  decide +kernel

theorem parentsSix024 : Parents 6 twelve six.1 24 10 :=
  ((part24.append part26).append part28).append part31

end ConductorDescent.Census24
