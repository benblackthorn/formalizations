module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 16

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1008.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC15_12 :
    walk (seed 15) (evaluate false 15) 8 0x111005000 0x21 = true := by
  decide +kernel

theorem testedC15_132 :
    walk (seed 15) (evaluate false 15) 7 0x111004000 0x231 = true := by
  decide +kernel

theorem testedC15_133 :
    walk (seed 15) (evaluate false 15) 7 0x111003100 0x331 = true := by
  decide +kernel

theorem testedC15_136 :
    walk (seed 15) (evaluate false 15) 7 0x110004100 0x631 = true := by
  decide +kernel

theorem testedC15_16 :
    walk (seed 15) (evaluate false 15) 8 0x110005100 0x61 = true := by
  decide +kernel

theorem testedC15_13 :
    walk (seed 15) (evaluate false 15) 8 0x111004100 0x31 = true := by
  refine descend [2, 3, 6] (by decide +kernel) ?_
  exact ⟨testedC15_132,
    testedC15_133,
    testedC15_136,
    trivial⟩

theorem testedC15_1 :
    walk (seed 15) (evaluate false 15) 9 0x111005100 0x1 = true := by
  refine descend [2, 3, 6] (by decide +kernel) ?_
  exact ⟨testedC15_12,
    testedC15_13,
    testedC15_16,
    trivial⟩

theorem entireC15 : checkAll false 15 = true :=
  testedC15_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
