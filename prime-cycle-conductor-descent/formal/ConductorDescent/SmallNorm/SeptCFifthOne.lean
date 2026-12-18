module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 17

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2520.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC16_000 :
    walk (seed 16) (evaluate false 16) 7 0x222001 0x0 = true := by
  decide +kernel

theorem testedC16_003 :
    walk (seed 16) (evaluate false 16) 7 0x221002 0x300 = true := by
  decide +kernel

theorem testedC16_03 :
    walk (seed 16) (evaluate false 16) 8 0x221003 0x30 = true := by
  decide +kernel

theorem testedC16_00 :
    walk (seed 16) (evaluate false 16) 8 0x222002 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedC16_000,
    testedC16_003,
    trivial⟩

theorem testedC16_0 :
    walk (seed 16) (evaluate false 16) 9 0x222003 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedC16_00,
    testedC16_03,
    trivial⟩

theorem entireC16 : checkAll false 16 = true :=
  testedC16_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
