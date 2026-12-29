module

public import RFCircuitSpace

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)

/-- The same deletion argument will prove both angular uniqueness and
nondegeneracy. It uses the actual dependence coefficients cᵢ. -/
theorem Frame.force (d : E) (hd : P.α d = 0) (hn : D.row P.a d = 1)
    (g : I → ℂ) (ha : g P.a = 0)
    (hv : ∑ i ∈ D.R, D.w i * g i * D.row i d = 0)
    (ht : ∀ k : P.T, ∑ i ∈ D.R, D.w i * g i * D.row i k = 0) :
    ∀ i ∈ D.R, g i = 0 := by
  let L : Module.Dual ℂ E := ∑ i ∈ D.R, (D.w i * g i) • D.row i
  have hL (x : E) : L x = ∑ i ∈ D.R, D.w i * g i * D.row i x := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hu : L P.u = 0 := by
    rw [hL]
    exact Finset.sum_eq_zero fun i hi => by rw [P.origin i hi, mul_zero]
  have he := P.extend_zero d hd hn L hu ((hL d).trans hv)
    (fun k => (hL k).trans (ht k))
  have hc : ∀ x, ∑ i ∈ D.R, D.c i * g i * D.ell i x = 0 := by
    intro x
    rw [D.row_relation, ← hL]
    exact he x
  intro i hi
  have hz := D.relation_zero_at P.a P.anchor (fun j => D.c j * g j)
    (by rw [ha, mul_zero]) hc i hi
  exact (mul_eq_zero.mp hz).resolve_left (D.c_ne i hi)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
