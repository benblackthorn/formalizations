module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 17

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2520.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD16_00 :
    walk (seed 16) (evaluate true 16) 8 0x222002 0x0 = true := by
  decide +kernel

theorem testedD16_03 :
    walk (seed 16) (evaluate true 16) 8 0x221003 0x30 = true := by
  decide +kernel

theorem testedD16_0 :
    walk (seed 16) (evaluate true 16) 9 0x222003 0x0 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedD16_00,
    testedD16_03,
    trivial⟩

theorem entireD16 : checkAll true 16 = true :=
  testedD16_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
