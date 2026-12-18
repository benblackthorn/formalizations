module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 119 through 128 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part119 : Parents 6 twelve six.1 119 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 119 2)) ?_
  decide +kernel

private theorem part121 : Parents 6 twelve six.1 121 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 121 3)) ?_
  decide +kernel

private theorem part124 : Parents 6 twelve six.1 124 2 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 124 2)) ?_
  decide +kernel

private theorem part126 : Parents 6 twelve six.1 126 3 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 6
    (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap) 126 3)) ?_
  decide +kernel

theorem parentsSix119 : Parents 6 twelve six.1 119 10 :=
  ((part119.append part121).append part124).append part126

end ConductorDescent.Census24
