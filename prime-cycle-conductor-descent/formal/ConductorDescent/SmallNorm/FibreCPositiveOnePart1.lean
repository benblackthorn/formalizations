module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 2, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 4480 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC1_100 :
    walk (seed 1) (test false 2) 7 0x111211 0x1 = true := by
  decide +kernel

theorem passC1_101 :
    walk (seed 1) (test false 2) 7 0x111202 0x101 = true := by
  decide +kernel

theorem passC1_102 :
    walk (seed 1) (test false 2) 7 0x111112 0x201 = true := by
  decide +kernel

theorem passC1_103 :
    walk (seed 1) (test false 2) 7 0x110212 0x301 = true := by
  decide +kernel

theorem passC1_11 :
    walk (seed 1) (test false 2) 8 0x111203 0x11 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
