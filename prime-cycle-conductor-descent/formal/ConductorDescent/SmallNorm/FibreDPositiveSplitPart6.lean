module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 4, part 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1560 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD3_13608 :
    walk (seed 3) (test true 3) 5 0x10110101 0x80631 = true := by
  decide +kernel

theorem passD3_1362 :
    walk (seed 3) (test true 3) 6 0x110110002 0x2631 = true := by
  decide +kernel

theorem passD3_1364 :
    walk (seed 3) (test true 3) 6 0x110100102 0x4631 = true := by
  decide +kernel

theorem passD3_1365 :
    walk (seed 3) (test true 3) 6 0x110010102 0x5631 = true := by
  decide +kernel

theorem passD3_1367 :
    walk (seed 3) (test true 3) 6 0x100110102 0x7631 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
