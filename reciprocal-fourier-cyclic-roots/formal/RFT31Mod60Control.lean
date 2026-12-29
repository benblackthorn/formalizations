module

public import RFT31Mod60Lists

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- Identity move on the modulo-sixty digit data. -/
abbrev unchanged : Move60 := ⟨0,false,⟨1,false,fun _ => false,fun _ => 0⟩⟩

theorem same (X : Digits) : accept X X unchanged = true := by
  rw [accept, decide_eq_true_eq]
  intro b j
  have hb : toggle false b = b := by cases b <;> rfl
  simp [baseDigit, movedDigit, hb, shift]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
