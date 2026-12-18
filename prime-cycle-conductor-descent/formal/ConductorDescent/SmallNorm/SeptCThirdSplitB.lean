module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 13

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 168.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC12_1 :
    walk (seed 12) (evaluate false 12) 9 0x111600 0x1 = true := by
  decide +kernel

theorem entireC12 : checkAll false 12 = true :=
  testedC12_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
