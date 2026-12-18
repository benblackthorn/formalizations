module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 2, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 3360 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD1_11 :
    walk (seed 1) (test true 2) 8 0x111203 0x11 = true := by
  decide +kernel

theorem passD1_120 :
    walk (seed 1) (test true 2) 7 0x111112 0x21 = true := by
  decide +kernel

theorem passD1_121 :
    walk (seed 1) (test true 2) 7 0x111103 0x121 = true := by
  decide +kernel

theorem passD1_122 :
    walk (seed 1) (test true 2) 7 0x111013 0x221 = true := by
  decide +kernel

theorem passD1_123 :
    walk (seed 1) (test true 2) 7 0x110113 0x321 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
