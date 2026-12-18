module

public import ConductorDescent.Census24.LayerTwelve
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 4 through 7 at twelve columns
-/

public section

namespace ConductorDescent.Census24

private theorem part4 : Empty 12 twelve 4 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 4 (0,0))))) ?_
  decide +kernel

private theorem part5 : Empty 12 twelve 5 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 5 (0,0))))) ?_
  decide +kernel

private theorem part6 : Empty 12 twelve 6 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 6 (0,0))))) ?_
  decide +kernel

private theorem part7 : Empty 12 twelve 7 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 7 (0,0))))) ?_
  decide +kernel

theorem emptyTwelve004 : Empty 12 twelve 4 4 :=
  ((part4.append part5).append part6).append part7

end ConductorDescent.Census24
