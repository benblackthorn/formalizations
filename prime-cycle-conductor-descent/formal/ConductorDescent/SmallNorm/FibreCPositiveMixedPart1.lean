module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 6, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1740 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC5_033 :
    walk (seed 5) (test false 3) 7 0x111220000 0x330 = true := by
  decide +kernel

theorem passC5_0343 :
    walk (seed 5) (test false 3) 6 0x111210000 0x3430 = true := by
  decide +kernel

theorem passC5_0344 :
    walk (seed 5) (test false 3) 6 0x111201000 0x4430 = true := by
  decide +kernel

theorem passC5_0345 :
    walk (seed 5) (test false 3) 6 0x111111000 0x5430 = true := by
  decide +kernel

theorem passC5_0346 :
    walk (seed 5) (test false 3) 6 0x110211000 0x6430 = true := by
  decide +kernel

theorem passC5_0353 :
    walk (seed 5) (test false 3) 6 0x111120000 0x3530 = true := by
  decide +kernel

theorem passC5_0354 :
    walk (seed 5) (test false 3) 6 0x111111000 0x4530 = true := by
  decide +kernel

theorem passC5_0355 :
    walk (seed 5) (test false 3) 6 0x111021000 0x5530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
