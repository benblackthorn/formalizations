module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 72 through 75 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part72 : Empty 6 six 72 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 72 (0,0))))) ?_
  decide +kernel

private theorem part73 : Empty 6 six 73 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 73 (0,0))))) ?_
  decide +kernel

private theorem part74 : Empty 6 six 74 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 74 (0,0))))) ?_
  decide +kernel

private theorem part75 : Empty 6 six 75 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 75 (0,0))))) ?_
  decide +kernel

theorem emptySix072 : Empty 6 six 72 4 :=
  ((part72.append part73).append part74).append part75

end ConductorDescent.Census24
