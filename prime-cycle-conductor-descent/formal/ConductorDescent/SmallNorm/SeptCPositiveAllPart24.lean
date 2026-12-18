module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 24

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 5.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_0367459a :
    walk (seed 6) (evaluate false 6) 2 0x100100000000 0xa9547630 = true := by
  decide +kernel

theorem testedC6_0367459b :
    walk (seed 6) (evaluate false 6) 2 0x10100000000 0xb9547630 = true := by
  decide +kernel

theorem testedC6_03674859a :
    walk (seed 6) (evaluate false 6) 1 0x100000000000 0xa95847630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
