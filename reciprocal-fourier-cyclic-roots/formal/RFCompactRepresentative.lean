module

public import RFCompactSphere

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open Module Filter Topology Escape

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E) {w : I → ℂ}

omit [FiniteDimensional ℂ E] in
theorem normalized_scale (z : E) (hz : z ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ unitSet E := by
  let c : ℂ := ↑(‖z‖⁻¹)
  have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : ‖c‖ = ‖z‖⁻¹ := by
    rw [show c = (↑(‖z‖⁻¹) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  have hnc : ‖c‖ ≠ 0 := by rw [hc]; exact inv_ne_zero h
  refine ⟨c, norm_ne_zero_iff.mp hnc, ?_⟩
  change ‖c • z‖ = 1
  rw [norm_smul, hc, inv_mul_cancel₀ h]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem critical_scale (w : I → ℂ) {z : E} (h : critical L w z)
    (c : ℂ) (hc : c ≠ 0) : critical L w (c • z) := by
  constructor
  · intro i
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero hc (h.1 i)
  · rw [scale_log, h.2, smul_zero]

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem ordinary_ne [Nonempty I] {z : E} (ho : Ordinary L z) : z ≠ 0 := by
  intro hz
  obtain ⟨i⟩ := ‹Nonempty I›
  apply ho i
  rw [hz, map_zero]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem unit_representative [Nonempty I] {z : E} (h : critical L w z) :
    ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ unitCritical L w := by
  obtain ⟨c, hc, hr⟩ := normalized_scale z (ordinary_ne L h.1)
  exact ⟨c, hc, hr, critical_scale L w h c hc⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
