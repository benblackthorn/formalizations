module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 16 through 19 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part16 : Empty 6 six 16 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 16 (0,0))))) ?_
  decide +kernel

private theorem part17 : Empty 6 six 17 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 17 (0,0))))) ?_
  decide +kernel

private theorem part18 : Empty 6 six 18 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 18 (0,0))))) ?_
  decide +kernel

private theorem part19 : Empty 6 six 19 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 19 (0,0))))) ?_
  decide +kernel

theorem emptySix016 : Empty 6 six 16 4 :=
  ((part16.append part17).append part18).append part19

end ConductorDescent.Census24
