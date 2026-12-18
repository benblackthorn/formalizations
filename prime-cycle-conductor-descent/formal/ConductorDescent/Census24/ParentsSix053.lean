module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 53 through 62 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part53 : Parents 6 twelve six.1 53 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 53 2)) ?_
  decide +kernel

private theorem part55 : Parents 6 twelve six.1 55 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 55 2)) ?_
  decide +kernel

private theorem part57 : Parents 6 twelve six.1 57 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 57 3)) ?_
  decide +kernel

private theorem part60 : Parents 6 twelve six.1 60 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 60 3)) ?_
  decide +kernel

theorem parentsSix053 : Parents 6 twelve six.1 53 10 :=
  ((part53.append part55).append part57).append part60

end ConductorDescent.Census24
