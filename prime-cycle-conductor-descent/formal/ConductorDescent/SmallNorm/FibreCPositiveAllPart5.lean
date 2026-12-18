module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 7, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 66 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC6_036748 :
    walk (seed 6) (test false 4) 4 0x111000100000 0x847630 = true := by
  decide +kernel

theorem passC6_0367495 :
    walk (seed 6) (test false 4) 3 0x110100000000 0x5947630 = true := by
  decide +kernel

theorem passC6_0367498 :
    walk (seed 6) (test false 4) 3 0x110000100000 0x8947630 = true := by
  decide +kernel

theorem passC6_036749a :
    walk (seed 6) (test false 4) 3 0x100100100000 0xa947630 = true := by
  decide +kernel

theorem passC6_036749b :
    walk (seed 6) (test false 4) 3 0x10100100000 0xb947630 = true := by
  decide +kernel

theorem passC6_036754 :
    walk (seed 6) (test false 4) 4 0x111100000000 0x457630 = true := by
  decide +kernel

theorem passC6_036758 :
    walk (seed 6) (test false 4) 4 0x111000010000 0x857630 = true := by
  decide +kernel

theorem passC6_0367594 :
    walk (seed 6) (test false 4) 3 0x110100000000 0x4957630 = true := by
  decide +kernel

theorem passC6_0367598 :
    walk (seed 6) (test false 4) 3 0x110000010000 0x8957630 = true := by
  decide +kernel

theorem passC6_036759a :
    walk (seed 6) (test false 4) 3 0x100100010000 0xa957630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
