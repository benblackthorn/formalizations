module

public import BHP3WheelBasis


public section

/- First column BA−AB, second BA²−A²B, in the order 01,02.
Each correction is an explicit multiple of t⁵−1. -/
namespace BHP3Rect.Wheel
open Gauss BHP3Minor.Lift

variable {K : Type*} [CommRing K] {t : K}

theorem generic_entries (ht : t^5 = 1) :
    let A := genericBlock t
    let B := genericBlock (t^3)
    entry A B 1 = 1-t-t^2+t^3 ∧
    entry A B 2 = -2+t^2+t^3 ∧
    entry (A*A) B 1 = 1-t+2*t^2-2*t^4 ∧
    entry (A*A) B 2 = 1-2*t-3*t^3+4*t^4 := by
  dsimp only
  rw [(cube_letters ht).1]
  refine ⟨?_,?_,?_,?_⟩
  · simp [entry, Matrix.mul_apply, Fin.sum_univ_three, genericBlock]
    linear_combination (1-t^2-t) * ht
  · simp [entry, Matrix.mul_apply, Fin.sum_univ_three, genericBlock]
    linear_combination (t^3-2) * ht
  · simp [entry, Matrix.mul_apply, Fin.sum_univ_three, genericBlock]
    linear_combination (t^7-2*t^4+2*t^2-t+1) * ht
  · simp [entry, Matrix.mul_apply, Fin.sum_univ_three, genericBlock]
    linear_combination (-t^6+t^5+3*t^4-3*t^3-2*t+1) * ht

theorem generic_delta (ht : t^5 = 1) :
    delta (genericBlock t) (genericBlock (t^3)) = 10*t*(t-1) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := generic_entries ht
  rw [delta, h₁, h₂, h₃, h₄]
  linear_combination (6*t^2-5*t-3) * ht

end BHP3Rect.Wheel
