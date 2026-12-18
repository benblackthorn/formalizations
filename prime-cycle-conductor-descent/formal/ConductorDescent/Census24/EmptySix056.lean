module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 56 through 59 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part56 : Empty 6 six 56 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 56 (0,0))))) ?_
  decide +kernel

private theorem part57 : Empty 6 six 57 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 57 (0,0))))) ?_
  decide +kernel

private theorem part58 : Empty 6 six 58 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 58 (0,0))))) ?_
  decide +kernel

private theorem part59 : Empty 6 six 59 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 59 (0,0))))) ?_
  decide +kernel

theorem emptySix056 : Empty 6 six 56 4 :=
  ((part56.append part57).append part58).append part59

end ConductorDescent.Census24
