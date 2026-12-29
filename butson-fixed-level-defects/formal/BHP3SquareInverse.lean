module

public import BHP3FullGauge

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The signed inverse uses only the two fixed stripe identities.
The computation is on the original Site, not within a Fourier block. -/
namespace BHP3Rect.Square
open Gauss Full Paired

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) {u : F}

theorem vertical (hu : u ≠ 0) (i j k : Axis) :
    (∑ t : Axis, original ζ hζ u (i,j) (k,t)) = if i = k then 1 else 0 := by
  have h := congrFun (fixed_unit ζ hζ hu (fun r => if r = k then 1 else 0) 0) (i,j)
  change (∑ a : Site, original ζ hζ u (i,j) a *
    ((if a.1 = k then 1 else 0) + 0)) = (if i = k then 1 else 0) + 0 at h
  rw [Fintype.sum_prod_type_right] at h
  simpa [mul_ite] using h

theorem horizontal (hu : u ≠ 0) (i j l : Axis) :
    (∑ s : Axis, original ζ hζ u (i,j) (s,l)) = if j = l then 1 else 0 := by
  have h := congrFun (fixed_unit ζ hζ hu 0 (fun r => if r = l then 1 else 0)) (i,j)
  change (∑ a : Site, original ζ hζ u (i,j) a *
    (0 + (if a.2 = l then 1 else 0))) = 0 + (if j = l then 1 else 0) at h
  rw [Fintype.sum_prod_type] at h
  simpa [mul_ite] using h

theorem signed_pair (i j s t k l : Axis) :
    original ζ hζ u (i,j) (s,t) * original ζ hζ (-u) (s,t) (k,l) =
    original ζ hζ u (i,j) (k,t) * original ζ hζ u (k,j) (s,l) := by
  have e : u * rect (i,j) (s,t) + -u * rect (s,t) (k,l) =
      u * rect (i,j) (k,t) + u * rect (k,j) (s,l) := by
    simp only [rect]
    ring1
  unfold Full.original literal
  simp only [Matrix.of_apply]
  rw [mul_mul_mul_comm,← (phase ζ hζ).add,e,(phase ζ hζ).add]
  exact (mul_mul_mul_comm _ _ _ _).symm

theorem forward (hu : u ≠ 0) :
    original ζ hζ u * original ζ hζ (-u) = 1 := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [signed_pair,← Finset.sum_mul,vertical ζ hζ hu,← Finset.mul_sum,
    horizontal ζ hζ hu,Matrix.one_apply]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi,hj]

theorem backward (hu : u ≠ 0) :
    original ζ hζ (-u) * original ζ hζ u = 1 := by
  simpa only [neg_neg] using forward ζ hζ (neg_ne_zero.mpr hu)

end BHP3Rect.Square
