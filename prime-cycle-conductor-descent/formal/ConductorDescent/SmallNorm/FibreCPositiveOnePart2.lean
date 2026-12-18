module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 2, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 3920 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC1_120 :
    walk (seed 1) (test false 2) 7 0x111112 0x21 = true := by
  decide +kernel

theorem passC1_121 :
    walk (seed 1) (test false 2) 7 0x111103 0x121 = true := by
  decide +kernel

theorem passC1_122 :
    walk (seed 1) (test false 2) 7 0x111013 0x221 = true := by
  decide +kernel

theorem passC1_123 :
    walk (seed 1) (test false 2) 7 0x110113 0x321 = true := by
  decide +kernel

theorem passC1_130 :
    walk (seed 1) (test false 2) 7 0x110212 0x31 = true := by
  decide +kernel

theorem passC1_131 :
    walk (seed 1) (test false 2) 7 0x110203 0x131 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
