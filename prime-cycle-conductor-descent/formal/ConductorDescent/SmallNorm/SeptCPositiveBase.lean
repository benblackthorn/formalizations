module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1260.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC0_10 :
    walk (seed 0) (evaluate false 0) 8 0x323 0x1 = true := by
  decide +kernel

theorem testedC0_11 :
    walk (seed 0) (evaluate false 0) 8 0x314 0x11 = true := by
  decide +kernel

theorem testedC0_12 :
    walk (seed 0) (evaluate false 0) 8 0x224 0x21 = true := by
  decide +kernel

theorem testedC0_1 :
    walk (seed 0) (evaluate false 0) 9 0x324 0x1 = true := by
  refine descend [0, 1, 2] (by decide +kernel) ?_
  exact ⟨testedC0_10,
    testedC0_11,
    testedC0_12,
    trivial⟩

theorem entireC0 : checkAll false 0 = true :=
  testedC0_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
