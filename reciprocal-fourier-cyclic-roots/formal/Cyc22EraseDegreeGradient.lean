module

public import Cyc22EraseDegreeLinear

public section

/- All inverse slots are retained. The omitted gradient component
   follows from the actual normalized anchor, not generic rank. -/
noncomputable section
namespace Cyc22.LengthInterface.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped BigOperators Classical

variable (q : ℂ)
variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem euler (x : G → R) (d : Mark → R) :
    (∑ s, forms q x s * d s) = ∑ i, x i * differential q d i := by
  simp only [expand q x,Finset.sum_mul,smul_mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← dual_read,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => (mul_smul_comm _ _ _).symm

/-- Coordinatewise scalar multiplication by the prescribed mark weights. -/
@[expose] def scale (w : Mark → ℂ) (z : Mark → R) (s : Mark) := w s • z s
/-- Coordinatewise scalar multiplication by the inverse mark weights. -/
@[expose] def unscale (w : Mark → ℂ) (d : Mark → R) (s : Mark) := (w s)⁻¹ • d s

theorem scale_unscale {w : Mark → ℂ} (nw : ∀ s, w s ≠ 0) (d : Mark → R) :
    scale w (unscale w d) = d := by
  funext s
  rw [scale,unscale,smul_smul,mul_inv_cancel₀ (nw s),one_smul]

theorem unscale_scale {w : Mark → ℂ} (nw : ∀ s, w s ≠ 0) (z : Mark → R) :
    unscale w (scale w z) = z := by
  funext s
  rw [unscale,scale,smul_smul,inv_mul_cancel₀ (nw s),one_smul]

/-- Anchor, reciprocal equations and off-origin vanishing of the weighted differential. -/
structure Weighted (w : Mark → ℂ) (x : G → R) (z : Mark → R) : Prop where
  anchor : x 0 = 1
  inv : ∀ s, forms q x s * z s = 1
  deriv : ∀ i, i ≠ 0 → differential q (scale w z) i = 0

variable {q} {w : Mark → ℂ} {x : G → R} {z : Mark → R}

theorem scaled_row (h : Weighted q w x z) (s : Mark) :
    forms q x s * scale w z s = algebraMap ℂ R (w s) := by
  rw [scale,mul_smul_comm,h.inv,Algebra.smul_def,mul_one]

theorem omitted (total : (∑ s, w s) = 0) (h : Weighted q w x z) :
    ∀ i, differential q (scale w z) i = 0 := by
  have sum := euler q x (scale w z)
  simp only [scaled_row h,← map_sum,total,map_zero] at sum
  rw [Minor.rest_sum (0:G),h.anchor,one_mul] at sum
  have rest : (∑ k : Minor.Rest (0:G), x k.val * differential q (scale w z) k.val) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h.deriv _ k.property,mul_zero]
  rw [rest,add_zero] at sum
  intro i
  by_cases a : i = 0
  · subst i
    exact sum.symm
  · exact h.deriv i a

end Cyc22.LengthInterface.Nonresonant
end
