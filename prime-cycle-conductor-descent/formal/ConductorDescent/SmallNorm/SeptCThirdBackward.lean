module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 10

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 36.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC9_0 :
    walk (seed 9) (evaluate false 9) 9 0x720 0x0 = true := by
  decide +kernel

theorem entireC9 : checkAll false 9 = true :=
  testedC9_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
