module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 12 through 15 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part12 : Empty 6 six 12 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 12 (0,0))))) ?_
  decide +kernel

private theorem part13 : Empty 6 six 13 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 13 (0,0))))) ?_
  decide +kernel

private theorem part14 : Empty 6 six 14 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 14 (0,0))))) ?_
  decide +kernel

private theorem part15 : Empty 6 six 15 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 15 (0,0))))) ?_
  decide +kernel

theorem emptySix012 : Empty 6 six 12 4 :=
  ((part12.append part13).append part14).append part15

end ConductorDescent.Census24
