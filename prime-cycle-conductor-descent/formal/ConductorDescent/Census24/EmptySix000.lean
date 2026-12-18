module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 0 through 3 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part0 : Empty 6 six 0 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 0 (0,0))))) ?_
  decide +kernel

private theorem part1 : Empty 6 six 1 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 1 (0,0))))) ?_
  decide +kernel

private theorem part2 : Empty 6 six 2 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 2 (0,0))))) ?_
  decide +kernel

private theorem part3 : Empty 6 six 3 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 3 (0,0))))) ?_
  decide +kernel

theorem emptySix000 : Empty 6 six 0 4 :=
  ((part0.append part1).append part2).append part3

end ConductorDescent.Census24
