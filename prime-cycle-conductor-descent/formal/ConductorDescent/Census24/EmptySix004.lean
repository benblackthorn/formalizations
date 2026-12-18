module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 4 through 7 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part4 : Empty 6 six 4 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 4 (0,0))))) ?_
  decide +kernel

private theorem part5 : Empty 6 six 5 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 5 (0,0))))) ?_
  decide +kernel

private theorem part6 : Empty 6 six 6 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 6 (0,0))))) ?_
  decide +kernel

private theorem part7 : Empty 6 six 7 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 7 (0,0))))) ?_
  decide +kernel

theorem emptySix004 : Empty 6 six 4 4 :=
  ((part4.append part5).append part6).append part7

end ConductorDescent.Census24
