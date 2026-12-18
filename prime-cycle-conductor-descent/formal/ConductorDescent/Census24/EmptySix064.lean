module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 64 through 67 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part64 : Empty 6 six 64 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 64 (0,0))))) ?_
  decide +kernel

private theorem part65 : Empty 6 six 65 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 65 (0,0))))) ?_
  decide +kernel

private theorem part66 : Empty 6 six 66 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 66 (0,0))))) ?_
  decide +kernel

private theorem part67 : Empty 6 six 67 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 67 (0,0))))) ?_
  decide +kernel

theorem emptySix064 : Empty 6 six 64 4 :=
  ((part64.append part65).append part66).append part67

end ConductorDescent.Census24
