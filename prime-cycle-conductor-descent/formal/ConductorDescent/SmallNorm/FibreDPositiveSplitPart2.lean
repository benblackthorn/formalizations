module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 4, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1960 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD3_10365 :
    walk (seed 3) (test true 3) 5 0x110010101 0x56301 = true := by
  decide +kernel

theorem passD3_10367 :
    walk (seed 3) (test true 3) 5 0x100110101 0x76301 = true := by
  decide +kernel

theorem passD3_10368 :
    walk (seed 3) (test true 3) 5 0x10110101 0x86301 = true := by
  decide +kernel

theorem passD3_120 :
    walk (seed 3) (test true 3) 7 0x111111001 0x21 = true := by
  decide +kernel

theorem passD3_123 :
    walk (seed 3) (test true 3) 7 0x111110002 0x321 = true := by
  decide +kernel

theorem passD3_1300 :
    walk (seed 3) (test true 3) 6 0x111110100 0x31 = true := by
  decide +kernel

theorem passD3_1302 :
    walk (seed 3) (test true 3) 6 0x111110001 0x2031 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
