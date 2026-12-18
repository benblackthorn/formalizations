module

import ConductorDescent.SmallNorm.SeptDFifthSplitPart1
public import ConductorDescent.SmallNorm.SeptDFifthSplitPart2

/-!
# Dihedral time, projected inventory 18

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 3360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD17_003 :
    walk (seed 17) (evaluate true 17) 7 0x111110002 0x300 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedD17_0030,
    testedD17_0034,
    testedD17_0035,
    testedD17_0036,
    trivial⟩

theorem testedD17_00 :
    walk (seed 17) (evaluate true 17) 8 0x111111002 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedD17_000,
    testedD17_003,
    trivial⟩

theorem testedD17_03 :
    walk (seed 17) (evaluate true 17) 8 0x111110003 0x30 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedD17_030,
    testedD17_034,
    testedD17_035,
    testedD17_036,
    trivial⟩

theorem testedD17_0 :
    walk (seed 17) (evaluate true 17) 9 0x111111003 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedD17_00,
    testedD17_03,
    trivial⟩

theorem entireD17 : checkAll true 17 = true :=
  testedD17_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
