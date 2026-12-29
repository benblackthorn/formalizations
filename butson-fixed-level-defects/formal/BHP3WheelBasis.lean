module

public import BHP3GaussRestriction
public import BHP3MinorLift


public section

/- Ordered basis e₀, A e₀, A² e₀. The same 3×3 columns are used on
both letters. This determinant is not the commutator minor delta. -/
namespace BHP3Rect.Wheel
open Gauss BHP3Minor.Lift

variable {K : Type*} [CommRing K] {t : K}

/-- Minor testing independence of the first columns of the identity, `A` and its square. -/
@[expose] def pivot (A : Raw K) : K := A 1 0 * (A*A) 2 0 - A 2 0 * (A*A) 1 0

theorem seeds (ht : t^5 = 1) :
    pivot (genericBlock t) = 8*(1-t) ∧
    pivot (specialBlock t) = 8*t^3*(t-1) := by
  constructor
  · simp [pivot, Matrix.mul_apply, Fin.sum_univ_three, genericBlock]
    linear_combination 4*(t^5 + 2 - 2*t) * ht
  · simp [pivot, Matrix.mul_apply, Fin.sum_univ_three, specialBlock]
    linear_combination -4*t^3 * ht

theorem cube_letters (ht : t^5 = 1) :
    genericBlock (t^3) =
      !![0,t^4,-(t^3); 2*t^4,t^3,t^2; -(2*t^3),t^2,t] ∧
    specialBlock (t^3) =
      !![0,t,1; 2*t,t^3,-(t^2); 2,-(t^2),t] := by
  have h₂ : (t^3)^2 = t := by linear_combination t * ht
  have h₃ : (t^3)^3 = t^4 := by linear_combination t^4 * ht
  have h₄ : (t^3)^4 = t^2 := by linear_combination (t^7+t^2) * ht
  unfold genericBlock specialBlock
  rw [h₂, h₃, h₄]
  exact ⟨rfl,rfl⟩

end BHP3Rect.Wheel
