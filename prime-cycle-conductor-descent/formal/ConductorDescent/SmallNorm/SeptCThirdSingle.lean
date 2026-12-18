module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 14

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 756.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC13_0 :
    walk (seed 13) (evaluate false 13) 9 0x5220 0x0 = true := by
  decide +kernel

theorem entireC13 : checkAll false 13 = true :=
  testedC13_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
