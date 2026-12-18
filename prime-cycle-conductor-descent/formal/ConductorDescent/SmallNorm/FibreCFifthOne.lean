module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 17

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 2520 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC16_00 :
    walk (seed 16) (test false 2) 8 0x222002 0x0 = true := by
  decide +kernel

theorem passC16_030 :
    walk (seed 16) (test false 2) 7 0x221002 0x30 = true := by
  decide +kernel

theorem passC16_033 :
    walk (seed 16) (test false 2) 7 0x220003 0x330 = true := by
  decide +kernel

theorem passC16_034 :
    walk (seed 16) (test false 2) 7 0x211003 0x430 = true := by
  decide +kernel

theorem passC16_035 :
    walk (seed 16) (test false 2) 7 0x121003 0x530 = true := by
  decide +kernel

theorem passC16_03 :
    walk (seed 16) (test false 2) 8 0x221003 0x30 = true := by
  refine descend [0, 3, 4, 5] (by decide +kernel) ?_
  exact ⟨passC16_030,
    passC16_033,
    passC16_034,
    passC16_035,
    trivial⟩

theorem passC16_0 :
    walk (seed 16) (test false 2) 9 0x222003 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨passC16_00,
    passC16_03,
    trivial⟩

theorem fullC16 : check (seed 16) false = true :=
  passC16_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
