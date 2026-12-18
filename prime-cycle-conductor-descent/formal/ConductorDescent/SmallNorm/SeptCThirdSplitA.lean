module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 12

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 168.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC11_2 :
    walk (seed 11) (evaluate false 11) 9 0x111060 0x2 = true := by
  decide +kernel

theorem entireC11 : checkAll false 11 = true :=
  testedC11_2

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
