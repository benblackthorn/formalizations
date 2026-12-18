module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 68 through 71 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part68 : Empty 6 six 68 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 68 (0,0))))) ?_
  decide +kernel

private theorem part69 : Empty 6 six 69 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 69 (0,0))))) ?_
  decide +kernel

private theorem part70 : Empty 6 six 70 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 70 (0,0))))) ?_
  decide +kernel

private theorem part71 : Empty 6 six 71 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 71 (0,0))))) ?_
  decide +kernel

theorem emptySix068 : Empty 6 six 68 4 :=
  ((part68.append part69).append part70).append part71

end ConductorDescent.Census24
