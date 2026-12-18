module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 28 through 31 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part28 : Empty 6 six 28 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 28 (0,0))))) ?_
  decide +kernel

private theorem part29 : Empty 6 six 29 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 29 (0,0))))) ?_
  decide +kernel

private theorem part30 : Empty 6 six 30 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 30 (0,0))))) ?_
  decide +kernel

private theorem part31 : Empty 6 six 31 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 31 (0,0))))) ?_
  decide +kernel

theorem emptySix028 : Empty 6 six 28 4 :=
  ((part28.append part29).append part30).append part31

end ConductorDescent.Census24
