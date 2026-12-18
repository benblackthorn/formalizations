module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 0 through 6 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part0 : Parents 6 twelve six.1 0 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 0 2)) ?_
  decide +kernel

private theorem part2 : Parents 6 twelve six.1 2 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 2 2)) ?_
  decide +kernel

private theorem part4 : Parents 6 twelve six.1 4 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 4 2)) ?_
  decide +kernel

private theorem part6 : Parents 6 twelve six.1 6 1 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 6 1)) ?_
  decide +kernel

theorem parentsSix000 : Parents 6 twelve six.1 0 7 :=
  ((part0.append part2).append part4).append part6

end ConductorDescent.Census24
