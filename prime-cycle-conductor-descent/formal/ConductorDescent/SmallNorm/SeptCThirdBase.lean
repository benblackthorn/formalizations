module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 8

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 252.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC7_1 :
    walk (seed 7) (evaluate false 7) 9 0x216 0x1 = true := by
  decide +kernel

theorem entireC7 : checkAll false 7 = true :=
  testedC7_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
