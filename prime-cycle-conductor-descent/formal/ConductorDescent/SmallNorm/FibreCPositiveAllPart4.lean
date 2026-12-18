module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 7, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 248 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC6_03654 :
    walk (seed 6) (test false 4) 5 0x111110000000 0x45630 = true := by
  decide +kernel

theorem passC6_03657 :
    walk (seed 6) (test false 4) 5 0x111100010000 0x75630 = true := by
  decide +kernel

theorem passC6_036584 :
    walk (seed 6) (test false 4) 4 0x111010000000 0x485630 = true := by
  decide +kernel

theorem passC6_036587 :
    walk (seed 6) (test false 4) 4 0x111000010000 0x785630 = true := by
  decide +kernel

theorem passC6_036589 :
    walk (seed 6) (test false 4) 4 0x110010010000 0x985630 = true := by
  decide +kernel

theorem passC6_03659 :
    walk (seed 6) (test false 4) 5 0x110110010000 0x95630 = true := by
  decide +kernel

theorem passC6_036745 :
    walk (seed 6) (test false 4) 4 0x111100000000 0x547630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
