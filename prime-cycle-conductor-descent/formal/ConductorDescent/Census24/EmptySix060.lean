module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 60 through 63 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part60 : Empty 6 six 60 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 60 (0,0))))) ?_
  decide +kernel

private theorem part61 : Empty 6 six 61 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 61 (0,0))))) ?_
  decide +kernel

private theorem part62 : Empty 6 six 62 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 62 (0,0))))) ?_
  decide +kernel

private theorem part63 : Empty 6 six 63 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 63 (0,0))))) ?_
  decide +kernel

theorem emptySix060 : Empty 6 six 60 4 :=
  ((part60.append part61).append part62).append part63

end ConductorDescent.Census24
