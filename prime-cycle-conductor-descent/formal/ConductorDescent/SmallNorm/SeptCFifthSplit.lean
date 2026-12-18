module

import ConductorDescent.SmallNorm.SeptCFifthSplitPart1
import ConductorDescent.SmallNorm.SeptCFifthSplitPart2
import ConductorDescent.SmallNorm.SeptCFifthSplitPart3
public import ConductorDescent.SmallNorm.SeptCFifthSplitPart4

/-!
# Cyclic time, projected inventory 18

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 3360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC17_0003 :
    walk (seed 17) (evaluate false 17) 6 0x111110001 0x3000 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC17_00030,
    testedC17_00034,
    testedC17_00035,
    testedC17_00036,
    trivial⟩

theorem testedC17_000 :
    walk (seed 17) (evaluate false 17) 7 0x111111001 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedC17_0000,
    testedC17_0003,
    trivial⟩

theorem testedC17_0036 :
    walk (seed 17) (evaluate false 17) 6 0x110110002 0x6300 = true := by
  refine descend [0, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedC17_00360,
    testedC17_00364,
    testedC17_00365,
    testedC17_00367,
    testedC17_00368,
    trivial⟩

theorem testedC17_003 :
    walk (seed 17) (evaluate false 17) 7 0x111110002 0x300 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC17_0030,
    testedC17_0034,
    testedC17_0035,
    testedC17_0036,
    trivial⟩

theorem testedC17_00 :
    walk (seed 17) (evaluate false 17) 8 0x111111002 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedC17_000,
    testedC17_003,
    trivial⟩

theorem testedC17_03 :
    walk (seed 17) (evaluate false 17) 8 0x111110003 0x30 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC17_030,
    testedC17_034,
    testedC17_035,
    testedC17_036,
    trivial⟩

theorem testedC17_0 :
    walk (seed 17) (evaluate false 17) 9 0x111111003 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedC17_00,
    testedC17_03,
    trivial⟩

theorem entireC17 : checkAll false 17 = true :=
  testedC17_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
