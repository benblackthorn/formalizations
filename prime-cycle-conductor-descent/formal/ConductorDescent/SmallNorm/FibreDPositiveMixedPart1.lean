module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 6, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 3180 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD5_033 :
    walk (seed 5) (test true 3) 7 0x111220000 0x330 = true := by
  decide +kernel

theorem passD5_034 :
    walk (seed 5) (test true 3) 7 0x111211000 0x430 = true := by
  decide +kernel

theorem passD5_035 :
    walk (seed 5) (test true 3) 7 0x111121000 0x530 = true := by
  decide +kernel

theorem passD5_0363 :
    walk (seed 5) (test true 3) 6 0x110220000 0x3630 = true := by
  decide +kernel

theorem passD5_0364 :
    walk (seed 5) (test true 3) 6 0x110211000 0x4630 = true := by
  decide +kernel

theorem passD5_0365 :
    walk (seed 5) (test true 3) 6 0x110121000 0x5630 = true := by
  decide +kernel

theorem passD5_0367 :
    walk (seed 5) (test true 3) 6 0x100221000 0x7630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
