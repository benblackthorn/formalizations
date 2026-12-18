module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 18

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 3360 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD17_00 :
    walk (seed 17) (test true 3) 8 0x111111002 0x0 = true := by
  decide +kernel

theorem passD17_030 :
    walk (seed 17) (test true 3) 7 0x111110002 0x30 = true := by
  decide +kernel

theorem passD17_034 :
    walk (seed 17) (test true 3) 7 0x111100003 0x430 = true := by
  decide +kernel

theorem passD17_035 :
    walk (seed 17) (test true 3) 7 0x111010003 0x530 = true := by
  decide +kernel

theorem passD17_036 :
    walk (seed 17) (test true 3) 7 0x110110003 0x630 = true := by
  decide +kernel

theorem passD17_03 :
    walk (seed 17) (test true 3) 8 0x111110003 0x30 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passD17_030,
    passD17_034,
    passD17_035,
    passD17_036,
    trivial⟩

theorem passD17_0 :
    walk (seed 17) (test true 3) 9 0x111111003 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨passD17_00,
    passD17_03,
    trivial⟩

theorem fullD17 : check (seed 17) true = true :=
  passD17_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
