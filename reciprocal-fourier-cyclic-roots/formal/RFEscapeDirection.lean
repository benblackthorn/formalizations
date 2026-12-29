module

public import RFEscapeRatio

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  {Λ : Type*} {l : Filter Λ} {η : Λ → I → ℂ} {z : Λ → E}

/-- Forms whose normalized increments converge to the prescribed value.
There is no norm on the ambient dual in this argument. -/
noncomputable abbrev directions (l : Filter Λ) (z : Λ → E) : Submodule ℂ (Dual ℂ E) where
  carrier := {f | Tendsto (fun k => f (z k) / D.row P.a (z k)) l (𝓝 (f P.v))}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, LinearMap.zero_apply, zero_div]
    exact tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, add_div] at *
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc] at *
    exact tendsto_const_nhds.mul hf

theorem all_directions (h : Approach D.ell D.w P.u l η z) :
    D.spanRows ≤ directions P l z := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  have hi' : D.row i ∈ directions P l z := by
    change Tendsto (fun k => D.row i (z k) / D.row P.a (z k)) l (𝓝 (D.row i P.v))
    rw [P.direction i hi]
    simpa only [inv_div, inv_one] using (ratio P h i hi).inv₀ one_ne_zero
  have hs := (directions P l z).smul_mem (D.c i / D.w i)⁻¹ hi'
  rwa [Circuit.row, ← mul_smul, inv_mul_cancel₀ (div_ne_zero (D.c_ne i hi) (D.w_ne i)),
    one_smul] at hs

theorem read_direction (h : Approach D.ell D.w P.u l η z)
    (f : Dual ℂ E) (hf : f P.u = 0) :
    Tendsto (fun k => f (z k) / D.row P.a (z k)) l (𝓝 (f P.v)) := by
  have hf' : f ∈ D.spanRows := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D.spanRows)]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    obtain ⟨t, rfl⟩ := D.common_multiple P.u_ne P.point ((D.mem_coannihilator v).mp hv)
    rw [map_smul, hf, smul_zero]
  exact all_directions P h hf'

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
