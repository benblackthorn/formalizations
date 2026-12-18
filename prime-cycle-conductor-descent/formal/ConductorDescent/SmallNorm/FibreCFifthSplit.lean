module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 18

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 3360 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC17_00 :
    walk (seed 17) (test false 3) 8 0x111111002 0x0 = true := by
  decide +kernel

theorem passC17_030 :
    walk (seed 17) (test false 3) 7 0x111110002 0x30 = true := by
  decide +kernel

theorem passC17_034 :
    walk (seed 17) (test false 3) 7 0x111100003 0x430 = true := by
  decide +kernel

theorem passC17_035 :
    walk (seed 17) (test false 3) 7 0x111010003 0x530 = true := by
  decide +kernel

theorem passC17_036 :
    walk (seed 17) (test false 3) 7 0x110110003 0x630 = true := by
  decide +kernel

theorem passC17_03 :
    walk (seed 17) (test false 3) 8 0x111110003 0x30 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passC17_030,
    passC17_034,
    passC17_035,
    passC17_036,
    trivial⟩

theorem passC17_0 :
    walk (seed 17) (test false 3) 9 0x111111003 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨passC17_00,
    passC17_03,
    trivial⟩

theorem fullC17 : check (seed 17) false = true :=
  passC17_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
