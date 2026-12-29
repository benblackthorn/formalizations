module

public import RFT31MotionStatement
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Abel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

open CyclicFibre

variable {x y z : Time → ℂ} {u : Timeˣ} {ω : ℂ}

/-- Time permutation by a unit multiplier. -/
def linear (r : Timeˣ) : Time ≃ Time where
  toFun j := (r : Time) * j
  invFun j := (↑(r⁻¹) : Time) * j
  left_inv j := r.inv_mul_cancel_left j
  right_inv j := r.mul_inv_cancel_left j

/-- Affine time permutation with a positive unit multiplier term. -/
@[expose] def plus (r : Timeˣ) (s : Time) : Time ≃ Time where
  toFun j := s + (r : Time) * j
  invFun j := (↑(r⁻¹) : Time) * (j - s)
  left_inv j := by
    change (↑(r⁻¹) : Time) * (s + (r : Time) * j - s) = j
    rw [show s + (r : Time) * j - s = (r : Time) * j by abel, r.inv_mul_cancel_left]
  right_inv j := by
    change s + (r : Time) * ((↑(r⁻¹) : Time) * (j - s)) = j
    rw [r.mul_inv_cancel_left]
    abel

/-- Reflected affine time permutation including the lag. -/
@[expose] def minus (r : Timeˣ) (s h : Time) : Time ≃ Time where
  toFun j := s - (r : Time) * (j + h)
  invFun j := (↑(r⁻¹) : Time) * (s - j) - h
  left_inv j := by
    change (↑(r⁻¹) : Time) * (s - (s - (r : Time) * (j + h))) - h = j
    rw [sub_sub_cancel, r.inv_mul_cancel_left, add_sub_cancel_right]
  right_inv j := by
    change s - (r : Time) * ((↑(r⁻¹) : Time) * (s - j) - h + h) = j
    rw [sub_add_cancel, r.mul_inv_cancel_left, sub_sub_cancel]

/-- Relabel a word by multiplication of time by a unit. -/
noncomputable abbrev relabel (r : Timeˣ) (x : Row) : Row := fun j => x ((r : Time) * j)

theorem relabelLag (r : Timeˣ) (x : Row) (h : Time) :
    period (relabel r x) h = period x ((r : Time) * h) := by
  refine Fintype.sum_equiv (linear r) _ _ ?_
  intro j
  change x ((r : Time) * (j + h)) / x ((r : Time) * j) =
    x ((r : Time) * j + (r : Time) * h) / x ((r : Time) * j)
  rw [mul_add]

theorem sampleLag (r : Timeˣ) (s : Time) (e : Bool) (hx : x s ≠ 0) (h : Time) :
    period (sample r s e x) h = period x ((r : Time) * h) := by
  cases e
  · refine Fintype.sum_equiv (plus r s) _ _ ?_
    intro j
    change x (s + (r : Time) * (j + h)) / x s / (x (s + (r : Time) * j) / x s) =
      x (s + (r : Time) * j + (r : Time) * h) / x (s + (r : Time) * j)
    rw [div_div_div_cancel_right₀ hx, mul_add, add_assoc]
  · refine Fintype.sum_equiv (minus r s h) _ _ ?_
    intro j
    change x s / x (s - (r : Time) * (j + h)) / (x s / x (s - (r : Time) * j)) =
      x (s - (r : Time) * (j + h) + (r : Time) * h) / x (s - (r : Time) * (j + h))
    have hm : s - (r : Time) * (j + h) + (r : Time) * h = s - (r : Time) * j := by
      rw [mul_add]
      abel
    rw [div_div_div_cancel_left₀ _ _ hx, hm]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
