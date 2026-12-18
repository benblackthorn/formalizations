module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 6, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1860 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD5_0368 :
    walk (seed 5) (test true 3) 6 0x10221000 0x8630 = true := by
  decide +kernel

theorem passD5_0633 :
    walk (seed 5) (test true 3) 6 0x110220000 0x3360 = true := by
  decide +kernel

theorem passD5_0634 :
    walk (seed 5) (test true 3) 6 0x110211000 0x4360 = true := by
  decide +kernel

theorem passD5_0635 :
    walk (seed 5) (test true 3) 6 0x110121000 0x5360 = true := by
  decide +kernel

theorem passD5_0637 :
    walk (seed 5) (test true 3) 6 0x100221000 0x7360 = true := by
  decide +kernel

theorem passD5_0638 :
    walk (seed 5) (test true 3) 6 0x10221000 0x8360 = true := by
  decide +kernel

theorem passD5_067 :
    walk (seed 5) (test true 3) 7 0x100222000 0x760 = true := by
  decide +kernel

theorem passD5_068 :
    walk (seed 5) (test true 3) 7 0x10222000 0x860 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
