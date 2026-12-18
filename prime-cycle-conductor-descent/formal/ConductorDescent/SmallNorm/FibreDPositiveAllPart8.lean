module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 7, part 8

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 504 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD6_03695b :
    walk (seed 6) (test true 4) 4 0x10110010000 0xb59630 = true := by
  decide +kernel

theorem passD6_03697 :
    walk (seed 6) (test true 4) 5 0x110100110000 0x79630 = true := by
  decide +kernel

theorem passD6_03698 :
    walk (seed 6) (test true 4) 5 0x110010110000 0x89630 = true := by
  decide +kernel

theorem passD6_0369a :
    walk (seed 6) (test true 4) 5 0x100110110000 0xa9630 = true := by
  decide +kernel

theorem passD6_0369b :
    walk (seed 6) (test true 4) 5 0x10110110000 0xb9630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
