module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 44 through 47 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part44 : Empty 6 six 44 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 44 (0,0))))) ?_
  decide +kernel

private theorem part45 : Empty 6 six 45 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 45 (0,0))))) ?_
  decide +kernel

private theorem part46 : Empty 6 six 46 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 46 (0,0))))) ?_
  decide +kernel

private theorem part47 : Empty 6 six 47 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 47 (0,0))))) ?_
  decide +kernel

theorem emptySix044 : Empty 6 six 44 4 :=
  ((part44.append part45).append part46).append part47

end ConductorDescent.Census24
