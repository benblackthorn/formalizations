module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 20 through 23 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part20 : Empty 6 six 20 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 20 (0,0))))) ?_
  decide +kernel

private theorem part21 : Empty 6 six 21 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 21 (0,0))))) ?_
  decide +kernel

private theorem part22 : Empty 6 six 22 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 22 (0,0))))) ?_
  decide +kernel

private theorem part23 : Empty 6 six 23 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 23 (0,0))))) ?_
  decide +kernel

theorem emptySix020 : Empty 6 six 20 4 :=
  ((part20.append part21).append part22).append part23

end ConductorDescent.Census24
