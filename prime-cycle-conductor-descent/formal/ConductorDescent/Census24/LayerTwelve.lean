module

public import ConductorDescent.Census24.LayerSix

/-!
# The twelve-column layer

The marks give positions in the list sorted by the two packed
frames, followed by the proposed bounds. Every unmarked node
is assigned to a window.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Proposed active nodes, empty windows and references at length 12. -/
@[expose]
def twelveData : LayerData :=
  eval% ((delta% compact) 12 ((delta% layerProposal) ((delta% proposal) (delta% propose))
    6 (((delta% blockEntries) 6 (delta% sixData).1).map Prod.swap)
      [(118,8),(119,8),(142,8),(143,8),(274,8),(275,8),(280,8),(281,8),(294,8),(295,16),(297,128),
       (298,128),(300,8),(303,16),(313,16),(314,128),(315,128),(320,160),(321,160),(322,16),
       (358,8),(359,8),(364,8),(365,8),(389,128),(390,128),(399,8),(400,8),(403,8),(404,8),
       (405,128),(406,128),(409,8),(410,8),(411,8),(412,8),(417,160),(418,160),(425,8),(426,8)]
  ))

/-- The layer read by the comparison checks at length 12. -/
@[expose]
def twelve : Layer := unpackLayer 12 twelveData

end ConductorDescent.Census24
