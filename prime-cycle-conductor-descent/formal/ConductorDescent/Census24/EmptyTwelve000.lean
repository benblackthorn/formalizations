module

public import ConductorDescent.Census24.LayerTwelve
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 0 through 3 at twelve columns
-/

public section

namespace ConductorDescent.Census24

private theorem part0 : Empty 12 twelve 0 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 0 (0,0))))) ?_
  decide +kernel

private theorem part1 : Empty 12 twelve 1 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 1 (0,0))))) ?_
  decide +kernel

private theorem part2 : Empty 12 twelve 2 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 2 (0,0))))) ?_
  decide +kernel

private theorem part3 : Empty 12 twelve 3 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 12
    ((delta% Windows.tests) 12)
    ((delta% blockEntries) 12 ((delta% twelveData).2.1.getD 3 (0,0))))) ?_
  decide +kernel

theorem emptyTwelve000 : Empty 12 twelve 0 4 :=
  ((part0.append part1).append part2).append part3

end ConductorDescent.Census24
