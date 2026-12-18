module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 11

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1008.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC10_1 :
    walk (seed 10) (evaluate false 10) 9 0x111105 0x1 = true := by
  decide +kernel

theorem entireC10 : checkAll false 10 = true :=
  testedC10_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
