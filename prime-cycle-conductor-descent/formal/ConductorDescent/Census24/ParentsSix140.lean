module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 140 through 147 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part140 : Parents 6 twelve six.1 140 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 140 2)) ?_
  decide +kernel

private theorem part142 : Parents 6 twelve six.1 142 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 142 2)) ?_
  decide +kernel

private theorem part144 : Parents 6 twelve six.1 144 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 144 2)) ?_
  decide +kernel

private theorem part146 : Parents 6 twelve six.1 146 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 146 2)) ?_
  decide +kernel

theorem parentsSix140 : Parents 6 twelve six.1 140 8 :=
  ((part140.append part142).append part144).append part146

end ConductorDescent.Census24
