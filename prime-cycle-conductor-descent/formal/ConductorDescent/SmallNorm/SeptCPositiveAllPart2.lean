module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 24.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_0345697 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x7965430 = true := by
  decide +kernel

theorem testedC6_0345698 :
    walk (seed 6) (evaluate false 6) 3 0x110010000000 0x8965430 = true := by
  decide +kernel

theorem testedC6_034569a :
    walk (seed 6) (evaluate false 6) 3 0x100110000000 0xa965430 = true := by
  decide +kernel

theorem testedC6_034569b :
    walk (seed 6) (evaluate false 6) 3 0x10110000000 0xb965430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
