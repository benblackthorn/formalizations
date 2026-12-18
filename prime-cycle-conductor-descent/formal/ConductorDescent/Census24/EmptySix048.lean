module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 48 through 51 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part48 : Empty 6 six 48 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 48 (0,0))))) ?_
  decide +kernel

private theorem part49 : Empty 6 six 49 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 49 (0,0))))) ?_
  decide +kernel

private theorem part50 : Empty 6 six 50 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 50 (0,0))))) ?_
  decide +kernel

private theorem part51 : Empty 6 six 51 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 51 (0,0))))) ?_
  decide +kernel

theorem emptySix048 : Empty 6 six 48 4 :=
  ((part48.append part49).append part50).append part51

end ConductorDescent.Census24
