module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 6, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1350.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC5_0356 :
    walk (seed 5) (evaluate false 5) 6 0x110121000 0x6530 = true := by
  decide +kernel

theorem testedC5_0363 :
    walk (seed 5) (evaluate false 5) 6 0x110220000 0x3630 = true := by
  decide +kernel

theorem testedC5_0364 :
    walk (seed 5) (evaluate false 5) 6 0x110211000 0x4630 = true := by
  decide +kernel

theorem testedC5_0365 :
    walk (seed 5) (evaluate false 5) 6 0x110121000 0x5630 = true := by
  decide +kernel

theorem testedC5_03673 :
    walk (seed 5) (evaluate false 5) 5 0x100220000 0x37630 = true := by
  decide +kernel

theorem testedC5_03674 :
    walk (seed 5) (evaluate false 5) 5 0x100211000 0x47630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
