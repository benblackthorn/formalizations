module

public import RFCompactSphere

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open Module Filter Topology Escape

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E) {w : I → ℂ}

/-- A projective point can be recorded without arbitrary choices or
quotient topology. All linear readings are included. -/
noncomputable abbrev signature (z : E) (f : Dual ℂ E) : ℝ := ‖f z‖ / ‖z‖

omit [FiniteDimensional ℂ E] in
theorem signature_scale (z : E) (c : ℂ) (hc : c ≠ 0) :
    signature (c • z) = signature z := by
  funext f
  rw [signature, signature, map_smul, norm_smul, norm_smul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

theorem signature_continuous {z : E} (hz : z ≠ 0) : ContinuousAt signature z := by
  apply continuousAt_pi.mpr
  intro f
  exact (f.continuous_of_finiteDimensional.norm.continuousAt).div
    continuous_norm.continuousAt (norm_ne_zero_iff.mpr hz)

omit [FiniteDimensional ℂ E] in
theorem signature_zero {x y : E} (hy : y ≠ 0) (he : signature x = signature y)
    (f : Dual ℂ E) (hf : f x = 0) : f y = 0 := by
  have h := congrFun he f
  rw [signature, signature, hf, norm_zero, zero_div, eq_comm,
    div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hy), norm_eq_zero] at h
  exact h

theorem signature_line {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : signature x = signature y) : ∃ c : ℂ, c ≠ 0 ∧ c • x = y := by
  obtain ⟨α, hα⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  have h : α y • x = y := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro f
    have hv := signature_zero hy he (f - f x • α) (by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hα, smul_eq_mul, mul_one, sub_self])
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at hv
    rw [map_sub, map_smul, smul_eq_mul, mul_comm, ← hv, sub_self]
  refine ⟨α y, ?_, h⟩
  intro hn
  rw [hn, zero_smul] at h
  exact hy h.symm

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
