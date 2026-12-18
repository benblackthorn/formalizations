module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 4, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1680 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD3_132 :
    walk (seed 3) (test true 3) 7 0x111110002 0x231 = true := by
  decide +kernel

theorem passD3_1340 :
    walk (seed 3) (test true 3) 6 0x111100101 0x431 = true := by
  decide +kernel

theorem passD3_1342 :
    walk (seed 3) (test true 3) 6 0x111100002 0x2431 = true := by
  decide +kernel

theorem passD3_1345 :
    walk (seed 3) (test true 3) 6 0x111000102 0x5431 = true := by
  decide +kernel

theorem passD3_1346 :
    walk (seed 3) (test true 3) 6 0x110100102 0x6431 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
