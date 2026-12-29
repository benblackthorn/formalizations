module

public import RFEscapeDirection
public import RFDeconeMovingEquiv

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ P.T)
  {Λ : Type*} {l : Filter Λ} {η : Λ → I → ℂ} {z : Λ → E}

/-- Scalar-invariant formulas on ambient representatives. Each division
is separately justified on the ordinary patch in the readback. -/
noncomputable abbrev radius (z : E) := D.row P.a z / P.α z

/-- Tangential coordinate divided by the distinguished circuit row. -/
noncomputable abbrev tilt (z : E) (i : ι) := readCoord P b i z / D.row P.a z

/-- Scaled reciprocal coordinates on and off the circuit. -/
noncomputable abbrev denoms (z : E) (i : I) :=
  if i ∈ D.R then D.row P.a z / D.row i z else P.α z / D.ell i z

/-- Normal row evaluated at the lifted tangential and reciprocal coordinates. -/
noncomputable abbrev normal (w : I → ℂ) (z : E) :=
  normalRow P b w (tilt P b z) (denoms P z)

/-- Boundary chart coordinates including the inverse normal value. -/
noncomputable abbrev liftRows (w : I → ℂ) (z : E) : Index I ι → ℂ :=
  pack (radius P z) (normal P b w z)⁻¹ (tilt P b z) (denoms P z)

theorem radius_limit (h : Approach D.ell D.w P.u l η z) :
    Tendsto (fun k => radius P (z k)) l (𝓝 0) := by
  have hn : P.α P.u ≠ 0 := by rw [P.unit]; exact one_ne_zero
  have hg := (h.point (D.row P.a)).div (h.point P.α) hn
  rw [P.origin P.a P.anchor, zero_div] at hg
  exact hg

omit [Fintype ι] in
theorem tilt_limit (h : Approach D.ell D.w P.u l η z) (i : ι) :
    Tendsto (fun k => tilt P b (z k) i) l (𝓝 0) := by
  have hg := read_direction P h (readCoord P b i) (coord_u P b i)
  rw [coord_v] at hg
  exact hg

theorem denom_limit (h : Approach D.ell D.w P.u l η z) (i : I) :
    Tendsto (fun k => denoms P (z k) i) l (𝓝 (invAt P i)) := by
  by_cases hi : i ∈ D.R
  · simp only [denoms, invAt, ite_eq_left hi]
    exact ratio P h i hi
  · have hg := (h.point P.α).div (h.point (D.ell i)) (P.outside i (Finset.mem_compl.mpr hi))
    rw [P.unit, one_div] at hg
    simp only [denoms, invAt, ite_eq_right hi]
    exact hg

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
