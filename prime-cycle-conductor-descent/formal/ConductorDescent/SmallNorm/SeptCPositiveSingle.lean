module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 560.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC4_0 :
    walk (seed 4) (evaluate false 4) 9 0x333000 0x0 = true := by
  decide +kernel

theorem entireC4 : checkAll false 4 = true :=
  testedC4_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
