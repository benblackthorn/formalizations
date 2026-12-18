module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 32 through 35 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part32 : Empty 6 six 32 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 32 (0,0))))) ?_
  decide +kernel

private theorem part33 : Empty 6 six 33 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 33 (0,0))))) ?_
  decide +kernel

private theorem part34 : Empty 6 six 34 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 34 (0,0))))) ?_
  decide +kernel

private theorem part35 : Empty 6 six 35 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 35 (0,0))))) ?_
  decide +kernel

theorem emptySix032 : Empty 6 six 32 4 :=
  ((part32.append part33).append part34).append part35

end ConductorDescent.Census24
