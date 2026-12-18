module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 85 through 96 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part85 : Parents 6 twelve six.1 85 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 85 3)) ?_
  decide +kernel

private theorem part88 : Parents 6 twelve six.1 88 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 88 3)) ?_
  decide +kernel

private theorem part91 : Parents 6 twelve six.1 91 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 91 3)) ?_
  decide +kernel

private theorem part94 : Parents 6 twelve six.1 94 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 94 3)) ?_
  decide +kernel

theorem parentsSix085 : Parents 6 twelve six.1 85 12 :=
  ((part85.append part88).append part91).append part94

end ConductorDescent.Census24
