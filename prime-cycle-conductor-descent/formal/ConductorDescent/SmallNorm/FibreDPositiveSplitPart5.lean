module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 4, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1440 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD3_1350 :
    walk (seed 3) (test true 3) 6 0x111010101 0x531 = true := by
  decide +kernel

theorem passD3_1352 :
    walk (seed 3) (test true 3) 6 0x111010002 0x2531 = true := by
  decide +kernel

theorem passD3_1354 :
    walk (seed 3) (test true 3) 6 0x111000102 0x4531 = true := by
  decide +kernel

theorem passD3_1356 :
    walk (seed 3) (test true 3) 6 0x110010102 0x6531 = true := by
  decide +kernel

theorem passD3_13600 :
    walk (seed 3) (test true 3) 5 0x110110100 0x631 = true := by
  decide +kernel

theorem passD3_13602 :
    walk (seed 3) (test true 3) 5 0x110110001 0x20631 = true := by
  decide +kernel

theorem passD3_13604 :
    walk (seed 3) (test true 3) 5 0x110100101 0x40631 = true := by
  decide +kernel

theorem passD3_13605 :
    walk (seed 3) (test true 3) 5 0x110010101 0x50631 = true := by
  decide +kernel

theorem passD3_13607 :
    walk (seed 3) (test true 3) 5 0x100110101 0x70631 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
