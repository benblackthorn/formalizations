module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 4, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 360 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC3_1368 :
    walk (seed 3) (test false 3) 6 0x10110102 0x8631 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
