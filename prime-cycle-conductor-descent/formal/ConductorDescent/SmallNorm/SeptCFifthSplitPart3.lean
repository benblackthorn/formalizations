module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 18, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1080.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC17_00364 :
    walk (seed 17) (evaluate false 17) 5 0x110100002 0x46300 = true := by
  decide +kernel

theorem testedC17_00365 :
    walk (seed 17) (evaluate false 17) 5 0x110010002 0x56300 = true := by
  decide +kernel

theorem testedC17_00367 :
    walk (seed 17) (evaluate false 17) 5 0x100110002 0x76300 = true := by
  decide +kernel

theorem testedC17_00368 :
    walk (seed 17) (evaluate false 17) 5 0x10110002 0x86300 = true := by
  decide +kernel

theorem testedC17_030 :
    walk (seed 17) (evaluate false 17) 7 0x111110002 0x30 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
