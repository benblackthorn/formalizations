module

public import BHP3WheelBasis


public section

/- The special basis uses (00)+(11) first. This is not obtained
from a transpose of the generic family. -/
namespace BHP3Rect.Wheel
open Gauss BHP3Minor.Lift

variable {K : Type*} [CommRing K] {t : K}

theorem special_entries (ht : t^5 = 1) :
    let A := specialBlock t
    let B := specialBlock (t^3)
    entry A B 1 = -1+2*t^2-t^4 ∧
    entry A B 2 = -1-t+t^2+t^4 ∧
    entry (A*A) B 1 = -1-4*t+3*t^2+2*t^4 ∧
    entry (A*A) B 2 = 1-2*t+2*t^3-t^4 := by
  dsimp only
  rw [(cube_letters ht).2]
  refine ⟨?_,?_,?_,?_⟩
  · simp [entry, Matrix.mul_apply, Fin.sum_univ_three, specialBlock]
    linear_combination -ht
  · simp [entry, Matrix.mul_apply, Fin.sum_univ_three, specialBlock]
    linear_combination -ht
  · simp [entry, Matrix.mul_apply, Fin.sum_univ_three, specialBlock]
    linear_combination (t^4-t^3+t^2-2*t-1) * ht
  · simp [entry, Matrix.mul_apply, Fin.sum_univ_three, specialBlock]
    linear_combination (t^3-2*t+1) * ht

theorem special_delta (ht : t^5 = 1) :
    delta (specialBlock t) (specialBlock (t^3)) = 10*(1-t) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := special_entries ht
  rw [delta, h₁, h₂, h₃, h₄]
  linear_combination (12-7*t-2*t^2-t^3) * ht

end BHP3Rect.Wheel
