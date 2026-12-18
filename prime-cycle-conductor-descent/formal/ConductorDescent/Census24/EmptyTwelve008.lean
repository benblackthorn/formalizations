module

public import ConductorDescent.Census24.LayerTwelve
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 8 through 11 at twelve columns
-/

public section

namespace ConductorDescent.Census24

private theorem part8 : Empty 12 twelve 8 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 8 (0,0))))) ?_
  decide +kernel

private theorem part9 : Empty 12 twelve 9 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 9 (0,0))))) ?_
  decide +kernel

private theorem part10 : Empty 12 twelve 10 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 10 (0,0))))) ?_
  decide +kernel

private theorem part11 : Empty 12 twelve 11 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 11 (0,0))))) ?_
  decide +kernel

theorem emptyTwelve008 : Empty 12 twelve 8 4 :=
  ((part8.append part9).append part10).append part11

end ConductorDescent.Census24
