module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 17

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 2520 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD16_00 :
    walk (seed 16) (test true 2) 8 0x222002 0x0 = true := by
  decide +kernel

theorem passD16_030 :
    walk (seed 16) (test true 2) 7 0x221002 0x30 = true := by
  decide +kernel

theorem passD16_033 :
    walk (seed 16) (test true 2) 7 0x220003 0x330 = true := by
  decide +kernel

theorem passD16_034 :
    walk (seed 16) (test true 2) 7 0x211003 0x430 = true := by
  decide +kernel

theorem passD16_035 :
    walk (seed 16) (test true 2) 7 0x121003 0x530 = true := by
  decide +kernel

theorem passD16_03 :
    walk (seed 16) (test true 2) 8 0x221003 0x30 = true := by
  refine descend [0, 3, 4, 5] (by decide +kernel) ?_
  exact ⟨passD16_030,
    passD16_033,
    passD16_034,
    passD16_035,
    trivial⟩

theorem passD16_0 :
    walk (seed 16) (test true 2) 9 0x222003 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨passD16_00,
    passD16_03,
    trivial⟩

theorem fullD16 : check (seed 16) true = true :=
  passD16_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
