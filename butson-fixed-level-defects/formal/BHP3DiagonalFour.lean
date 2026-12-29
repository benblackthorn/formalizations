module

public import BHP3DiagonalSimple

import Mathlib.Algebra.BigOperators.Fin

public section

/- A local chart consists of one static line and the three signed
directions of its own cubic. Distinctness only uses Listed.labels. -/
namespace BHP3Rect.Spectrum.Listed
open Polynomial

/-- Assign one static label and three moving labels to a four-dimensional block. -/
@[expose] def pick (a : Static) (u : Route) (mate : Bool) : Bits → Point
  | (false,false) => .inl a
  | (false,true) => .inr ((u,0),mate)
  | (true,false) => .inr ((u,1),mate)
  | (true,true) => .inr ((u,2),mate)

theorem pick_injective (a : Static) (u : Route) (mate : Bool) :
    Function.Injective (pick a u mate) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  cases i <;> cases j <;> cases k <;> cases l <;> simp +decide [pick] at h ⊢

variable {z : ℂ} {r w : Fin 3 → ℂ}

theorem chart_lines {A : Matrix Bits Bits ℂ} (hi : Function.Injective (value z r w))
    (a : Static) (u : Route) (b : Bool)
    (hp : A.charpoly = (X-C (stable z a)) *
      ∏ i : Fin 3, ((X : ℂ[X])-C (moving z r w (u,i) b))) :
    Display A (fun i => value z r w (pick a u b i)) := by
  apply simple _ _ (hi.comp (pick_injective a u b))
  rw [hp, Fin.prod_univ_three, Fintype.prod_prod_type, bool_prod, bool_prod, bool_prod]
  simp only [Function.comp_apply, pick, value]
  ring1

theorem generic_display {A : Matrix Bits Bits ℂ} (hz : z^5 = 1)
    (hr : Generic z r) (hw : Generic (z^2) w) (hi : Function.Injective (value z r w))
    (u : Route) (hp : A.charpoly = (X-1)*g (2 : ℂ)⁻¹ (param z u)) :
    Display A (fun i => value z r w (pick (.inl false) u false i)) := by
  apply chart_lines hi (.inl false) u false
  change A.charpoly = (X-C (1 : ℂ)) * ∏ i : Fin 3, ((X : ℂ[X])-C (line r w u i))
  rw [map_one, generic_factors (routed hz hr hw u), hp]

theorem special_display {A : Matrix Bits Bits ℂ} (hz : z^5 = 1)
    (hr : Generic z r) (hw : Generic (z^2) w) (hi : Function.Injective (value z r w))
    (u : Route) (j : Fin 4)
    (hp : A.charpoly = (X-C (z^(j.val+1)))*s (2 : ℂ)⁻¹ ((param z u)^4)) :
    Display A (fun i => value z r w (pick (.inr j) u true i)) := by
  apply chart_lines hi (.inr j) u true
  change A.charpoly = (X-C (z^(j.val+1))) *
    ∏ i : Fin 3, ((X : ℂ[X])-C (param z u^2 * line r w u i))
  rw [special_factors (param_fifth hz u) (routed hz hr hw u), hp]

end BHP3Rect.Spectrum.Listed
