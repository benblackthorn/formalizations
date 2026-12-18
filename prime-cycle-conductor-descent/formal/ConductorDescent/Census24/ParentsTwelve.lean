module

public import ConductorDescent.Census24.LayerTwelve

/-!
# Active parents 0 through 39 at twelve columns
-/

public section

namespace ConductorDescent.Census24

private theorem part0 : Parents 12 done twelve.1 0 16 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 12
    (((delta% blockEntries) 12 (delta% twelveData).1).map Prod.swap) 0 16)) ?_
  decide +kernel

private theorem part16 : Parents 12 done twelve.1 16 16 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 12
    (((delta% blockEntries) 12 (delta% twelveData).1).map Prod.swap) 16 16)) ?_
  decide +kernel

private theorem part32 : Parents 12 done twelve.1 32 8 := by
  refine parents (by simp [Step]) (eval% ((delta% groupProposal)
    ((delta% proposal) (delta% propose)) 12
    (((delta% blockEntries) 12 (delta% twelveData).1).map Prod.swap) 32 8)) ?_
  decide +kernel

theorem parentsTwelve : Parents 12 done twelve.1 0 40 :=
  (part0.append part16).append part32

end ConductorDescent.Census24
