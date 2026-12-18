module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 6, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1140 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC5_0635 :
    walk (seed 5) (test false 3) 6 0x110121000 0x5360 = true := by
  decide +kernel

theorem passC5_0637 :
    walk (seed 5) (test false 3) 6 0x100221000 0x7360 = true := by
  decide +kernel

theorem passC5_0638 :
    walk (seed 5) (test false 3) 6 0x10221000 0x8360 = true := by
  decide +kernel

theorem passC5_067 :
    walk (seed 5) (test false 3) 7 0x100222000 0x760 = true := by
  decide +kernel

theorem passC5_068 :
    walk (seed 5) (test false 3) 7 0x10222000 0x860 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
