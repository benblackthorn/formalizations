module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 7, part 8

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 840 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC6_03689 :
    walk (seed 6) (test false 4) 5 0x110010110000 0x98630 = true := by
  decide +kernel

theorem passC6_03694 :
    walk (seed 6) (test false 4) 5 0x110110100000 0x49630 = true := by
  decide +kernel

theorem passC6_03695 :
    walk (seed 6) (test false 4) 5 0x110110010000 0x59630 = true := by
  decide +kernel

theorem passC6_03697 :
    walk (seed 6) (test false 4) 5 0x110100110000 0x79630 = true := by
  decide +kernel

theorem passC6_03698 :
    walk (seed 6) (test false 4) 5 0x110010110000 0x89630 = true := by
  decide +kernel

theorem passC6_0369a :
    walk (seed 6) (test false 4) 5 0x100110110000 0xa9630 = true := by
  decide +kernel

theorem passC6_0369b :
    walk (seed 6) (test false 4) 5 0x10110110000 0xb9630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
