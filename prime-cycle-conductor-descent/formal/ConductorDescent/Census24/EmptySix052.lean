module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 52 through 55 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part52 : Empty 6 six 52 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 52 (0,0))))) ?_
  decide +kernel

private theorem part53 : Empty 6 six 53 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 53 (0,0))))) ?_
  decide +kernel

private theorem part54 : Empty 6 six 54 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 54 (0,0))))) ?_
  decide +kernel

private theorem part55 : Empty 6 six 55 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 55 (0,0))))) ?_
  decide +kernel

theorem emptySix052 : Empty 6 six 52 4 :=
  ((part52.append part53).append part54).append part55

end ConductorDescent.Census24
