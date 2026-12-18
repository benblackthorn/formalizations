module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 40 through 43 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part40 : Empty 6 six 40 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 40 (0,0))))) ?_
  decide +kernel

private theorem part41 : Empty 6 six 41 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 41 (0,0))))) ?_
  decide +kernel

private theorem part42 : Empty 6 six 42 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 42 (0,0))))) ?_
  decide +kernel

private theorem part43 : Empty 6 six 43 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 43 (0,0))))) ?_
  decide +kernel

theorem emptySix040 : Empty 6 six 40 4 :=
  ((part40.append part41).append part42).append part43

end ConductorDescent.Census24
