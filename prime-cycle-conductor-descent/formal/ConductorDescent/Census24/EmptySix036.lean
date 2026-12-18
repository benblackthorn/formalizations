module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 36 through 39 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part36 : Empty 6 six 36 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 36 (0,0))))) ?_
  decide +kernel

private theorem part37 : Empty 6 six 37 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 37 (0,0))))) ?_
  decide +kernel

private theorem part38 : Empty 6 six 38 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 38 (0,0))))) ?_
  decide +kernel

private theorem part39 : Empty 6 six 39 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 39 (0,0))))) ?_
  decide +kernel

theorem emptySix036 : Empty 6 six 36 4 :=
  ((part36.append part37).append part38).append part39

end ConductorDescent.Census24
