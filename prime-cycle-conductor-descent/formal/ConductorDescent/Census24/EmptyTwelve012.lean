module

public import ConductorDescent.Census24.LayerTwelve
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 12 through 13 at twelve columns
-/

public section

namespace ConductorDescent.Census24

private theorem part12 : Empty 12 twelve 12 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 12 (0,0))))) ?_
  decide +kernel

private theorem part13 : Empty 12 twelve 13 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 13 (0,0))))) ?_
  decide +kernel

theorem emptyTwelve012 : Empty 12 twelve 12 2 :=
  part12.append part13

end ConductorDescent.Census24
