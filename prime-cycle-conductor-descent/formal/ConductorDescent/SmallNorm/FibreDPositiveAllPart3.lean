module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 7, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 368 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD6_03649 :
    walk (seed 6) (test true 4) 5 0x110110100000 0x94630 = true := by
  decide +kernel

theorem passD6_03654 :
    walk (seed 6) (test true 4) 5 0x111110000000 0x45630 = true := by
  decide +kernel

theorem passD6_03657 :
    walk (seed 6) (test true 4) 5 0x111100010000 0x75630 = true := by
  decide +kernel

theorem passD6_036584 :
    walk (seed 6) (test true 4) 4 0x111010000000 0x485630 = true := by
  decide +kernel

theorem passD6_036587 :
    walk (seed 6) (test true 4) 4 0x111000010000 0x785630 = true := by
  decide +kernel

theorem passD6_036589 :
    walk (seed 6) (test true 4) 4 0x110010010000 0x985630 = true := by
  decide +kernel

theorem passD6_03659 :
    walk (seed 6) (test true 4) 5 0x110110010000 0x95630 = true := by
  decide +kernel

theorem passD6_036745 :
    walk (seed 6) (test true 4) 4 0x111100000000 0x547630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
