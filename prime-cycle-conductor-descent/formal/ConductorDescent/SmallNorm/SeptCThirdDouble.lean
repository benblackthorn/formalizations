module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 15

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 504.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC14_1 :
    walk (seed 14) (evaluate false 14) 9 0x116100 0x1 = true := by
  decide +kernel

theorem entireC14 : checkAll false 14 = true :=
  testedC14_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
