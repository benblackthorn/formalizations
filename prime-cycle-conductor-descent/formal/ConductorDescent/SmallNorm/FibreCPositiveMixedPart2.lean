module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 6, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 2160 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC5_0356 :
    walk (seed 5) (test false 3) 6 0x110121000 0x6530 = true := by
  decide +kernel

theorem passC5_0363 :
    walk (seed 5) (test false 3) 6 0x110220000 0x3630 = true := by
  decide +kernel

theorem passC5_0364 :
    walk (seed 5) (test false 3) 6 0x110211000 0x4630 = true := by
  decide +kernel

theorem passC5_0365 :
    walk (seed 5) (test false 3) 6 0x110121000 0x5630 = true := by
  decide +kernel

theorem passC5_0367 :
    walk (seed 5) (test false 3) 6 0x100221000 0x7630 = true := by
  decide +kernel

theorem passC5_0368 :
    walk (seed 5) (test false 3) 6 0x10221000 0x8630 = true := by
  decide +kernel

theorem passC5_0633 :
    walk (seed 5) (test false 3) 6 0x110220000 0x3360 = true := by
  decide +kernel

theorem passC5_0634 :
    walk (seed 5) (test false 3) 6 0x110211000 0x4360 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
