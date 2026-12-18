module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 4, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1200 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD3_1304 :
    walk (seed 3) (test true 3) 6 0x111100101 0x4031 = true := by
  decide +kernel

theorem passD3_1305 :
    walk (seed 3) (test true 3) 6 0x111010101 0x5031 = true := by
  decide +kernel

theorem passD3_13060 :
    walk (seed 3) (test true 3) 5 0x110110100 0x6031 = true := by
  decide +kernel

theorem passD3_13062 :
    walk (seed 3) (test true 3) 5 0x110110001 0x26031 = true := by
  decide +kernel

theorem passD3_13064 :
    walk (seed 3) (test true 3) 5 0x110100101 0x46031 = true := by
  decide +kernel

theorem passD3_13065 :
    walk (seed 3) (test true 3) 5 0x110010101 0x56031 = true := by
  decide +kernel

theorem passD3_13067 :
    walk (seed 3) (test true 3) 5 0x100110101 0x76031 = true := by
  decide +kernel

theorem passD3_13068 :
    walk (seed 3) (test true 3) 5 0x10110101 0x86031 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
