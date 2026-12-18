module

public import ConductorDescent.Census24.LayerSix
import ConductorDescent.Census24.BankProposal

/-!
# Empty windows 24 through 27 at six columns
-/

public section

namespace ConductorDescent.Census24

private theorem part24 : Empty 6 six 24 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 24 (0,0))))) ?_
  decide +kernel

private theorem part25 : Empty 6 six 25 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 25 (0,0))))) ?_
  decide +kernel

private theorem part26 : Empty 6 six 26 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 26 (0,0))))) ?_
  decide +kernel

private theorem part27 : Empty 6 six 27 1 := by
  refine empty_window (by simp [Windows.Late]) (eval% ((delta% Windows.proposal) 6
    ((delta% Windows.tests) 6)
    ((delta% blockEntries) 6 ((delta% sixData).2.1.getD 27 (0,0))))) ?_
  decide +kernel

theorem emptySix024 : Empty 6 six 24 4 :=
  ((part24.append part25).append part26).append part27

end ConductorDescent.Census24
