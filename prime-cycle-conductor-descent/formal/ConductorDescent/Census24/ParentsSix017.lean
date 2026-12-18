module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 17 through 23 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part17 : Parents 6 twelve six.1 17 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 17 2)) ?_
  decide +kernel

private theorem part19 : Parents 6 twelve six.1 19 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 19 2)) ?_
  decide +kernel

private theorem part21 : Parents 6 twelve six.1 21 1 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 21 1)) ?_
  decide +kernel

private theorem part22 : Parents 6 twelve six.1 22 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 22 2)) ?_
  decide +kernel

theorem parentsSix017 : Parents 6 twelve six.1 17 7 :=
  ((part17.append part19).append part21).append part22

end ConductorDescent.Census24
