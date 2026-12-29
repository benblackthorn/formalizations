module

public import RFT31EdgeRows
public import RFT31EdgeScale

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open Filter Topology

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {x u : I → ℂ}

/-- Rescale by the inverse of the chosen coordinate. -/
noncomputable abbrev dephase (o : I) (x : I → ℂ) : I → ℂ := (x o)⁻¹ • x

/-- The rescaled vector together with its reciprocal. -/
noncomputable abbrev gauge (o : I) (x : I → ℂ) : I ⊕ I → ℂ := paired (dephase o x)

omit [Fintype K] in
theorem dephase_mem (o : I) (h : torus A B w x) : dephase o x ∈ fibre A B w o :=
  ⟨inv_mul_cancel₀ (h.1 o), torus_scale h (inv_ne_zero (h.1 o))⟩

omit [Fintype K] in
theorem dephase_scale {o : I} (h : x ∈ fibre A B w o) {c : ℂ} (hc : c ≠ 0) :
    dephase o (c • x) = x := by
  unfold dephase
  rw [Pi.smul_apply, smul_eq_mul, h.1, mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

omit [Fintype K] in
theorem gauge_continuous (A B : K → I → ℂ) (w : K → ℂ) (o : I) :
    ContinuousOn (gauge o) (spherical A B w) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  change Tendsto (gauge o) (𝓝 z) (𝓝 (gauge o z))
  have hj (j : I) : Tendsto (fun x : I → ℂ => x j) (𝓝 z) (𝓝 (z j)) :=
    (continuous_apply j).tendsto z
  have hd (j : I) : Tendsto (fun x => dephase o x j) (𝓝 z) (𝓝 (dephase o z j)) :=
    ((hj o).inv₀ (hz.2.1 o)).mul (hj j)
  apply tendsto_pi_nhds.mpr
  intro t
  cases t with
  | inl j => exact hd j
  | inr j => exact (hd j).inv₀ ((dephase_mem o hz.2).2.1 j)

omit [Fintype K] in
theorem image_gauge (A B : K → I → ℂ) (w : K → ℂ) (o : I) :
    gauge o '' spherical A B w = Rect.points (equations A B w o) ℂ := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact paired_mem (dephase_mem o hx.2)
  · intro h
    obtain ⟨hx, he⟩ := recover h
    obtain ⟨c, hc, hz⟩ := has_representative hx
    exact ⟨_, hz, (congrArg paired (dephase_scale hx hc)).trans he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
