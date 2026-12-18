module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 4, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_10346 :
    walk (seed 3) (evaluate false 3) 5 0x110100101 0x64301 = true := by
  decide +kernel

theorem testedC3_10350 :
    walk (seed 3) (evaluate false 3) 5 0x111010100 0x5301 = true := by
  decide +kernel

theorem testedC3_10352 :
    walk (seed 3) (evaluate false 3) 5 0x111010001 0x25301 = true := by
  decide +kernel

theorem testedC3_10354 :
    walk (seed 3) (evaluate false 3) 5 0x111000101 0x45301 = true := by
  decide +kernel

theorem testedC3_10356 :
    walk (seed 3) (evaluate false 3) 5 0x110010101 0x65301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
