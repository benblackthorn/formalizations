module

public import RFEscapeNormal
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ P.T)

variable (w : I → ℂ) (z : E) (hg : P.α z ≠ 0) (ho : D.Ordinary z)
  (hc : D.omega w z = 0)

/-- This single map takes a representative to the existing decone
solution, on the exact open α(z)≠0 with each ℓᵢ(z)≠0. -/
@[expose] noncomputable def chartInput : Original P w ℂ where
  z := (P.α z)⁻¹ • Dual.eval ℂ E z
  h := fun i => P.α z / D.ell i z
  gauge := inv_mul_cancel₀ hg
  reciprocal i := by
    change ((P.α z)⁻¹ * D.ell i z) * (P.α z / D.ell i z) = 1
    calc
      _ = ((P.α z)⁻¹ * P.α z) * (D.ell i z * (D.ell i z)⁻¹) := by
        rw [div_eq_mul_inv]
        ring
      _ = 1 := by rw [inv_mul_cancel₀ hg, mul_inv_cancel₀ (ho i), one_mul]
  critical := by
    apply LinearMap.ext
    intro y
    change dlog D w (fun i => P.α z / D.ell i z) y = 0
    calc
      _ = P.α z * D.omega w z y := by
        rw [dlog_apply, D.omega_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv]
        ring
      _ = 0 := by rw [hc, LinearMap.zero_apply, mul_zero]

theorem input_z (f : Dual ℂ E) : (chartInput P w z hg ho hc).z f = f z / P.α z := by
  change (P.α z)⁻¹ * f z = _
  rw [div_eq_mul_inv, mul_comm]

theorem input_h (i : I) : (chartInput P w z hg ho hc).h i = P.α z / D.ell i z := rfl

include hg ho in
theorem radius_ne : radius P z ≠ 0 :=
  div_ne_zero (mt (D.row_zero P.a P.anchor z).mp (ho P.a)) hg

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
