module

public import RFEscapeInput

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ P.T)

variable (w : I → ℂ) (z : E) (hg : P.α z ≠ 0) (ho : D.Ordinary z)
  (hc : D.omega w z = 0) (hw : ∑ i, w i = 0)

theorem read_radius :
    (toChart P b w hw (chartInput P w z hg ho hc)).s = radius P z := by
  rw [toChart_s, input_z]

theorem read_tilt :
    (toChart P b w hw (chartInput P w z hg ho hc)).x = tilt P b z := by
  have hat : D.row P.a z ≠ 0 := mt (D.row_zero P.a P.anchor z).mp (ho P.a)
  have hu := (toChart P b w hw (chartInput P w z hg ho hc)).unit
  rw [read_radius, toChart_t] at hu
  funext j
  apply mul_left_cancel₀ (radius_ne P z hg ho)
  rw [toChart_x, extractCoords, ← mul_assoc, hu, one_mul, input_z, radius, tilt]
  field_simp

theorem read_denoms :
    (toChart P b w hw (chartInput P w z hg ho hc)).d = denoms P z := by
  rw [toChart_d, input_z]
  funext i
  by_cases hi : i ∈ D.R
  · rw [chartInv, ite_eq_left hi, input_h, smul_eq_mul, denoms, ite_eq_left hi]
    change (factor D i)⁻¹ * (D.row P.a z / P.α z * (P.α z / D.ell i z)) =
      D.row P.a z / (factor D i * D.ell i z)
    have hn := factor_ne D i hi
    have he := ho i
    field_simp
  · rw [chartInv, ite_eq_right hi, input_h, denoms, ite_eq_right hi]

include hg ho hc hw in
theorem read_radial :
    (∑ i ∈ D.R, w i) + radius P z * normal P b w z = 0 := by
  have he := (toChart P b w hw (chartInput P w z hg ho hc)).first
  rw [read_radius, read_tilt, read_denoms] at he
  exact he

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
