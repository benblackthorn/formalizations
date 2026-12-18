module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 9

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 36.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC8_0 :
    walk (seed 8) (evaluate false 8) 9 0x270 0x0 = true := by
  decide +kernel

theorem entireC8 : checkAll false 8 = true :=
  testedC8_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
