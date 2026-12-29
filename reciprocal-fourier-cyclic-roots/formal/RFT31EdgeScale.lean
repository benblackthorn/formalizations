module

public import RFT31EdgeSphere

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {x u : I → ℂ}

omit [Fintype K] in
theorem read_scale (A : K → I → ℂ) (x : I → ℂ) (c : ℂ) (k : K) :
    read A (c • x) k = c * read A x k := by
  simp only [read, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype I] in
theorem inverse_scale (x : I → ℂ) (c : ℂ) : inverse (c • x) = c⁻¹ • inverse x := by
  funext i
  simp only [inverse, Pi.smul_apply, smul_eq_mul, mul_inv]

omit [Fintype K] in
theorem torus_scale (h : torus A B w x) {c : ℂ} (hc : c ≠ 0) :
    torus A B w (c • x) := by
  refine ⟨fun i => mul_ne_zero hc (h.1 i), ?_⟩
  intro k
  unfold profile
  rw [inverse_scale, read_scale, read_scale, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]
  exact h.2 k

omit [Fintype K] in
theorem has_representative {o : I} (h : x ∈ fibre A B w o) :
    ∃ c : ℂ, c ≠ 0 ∧ c • x ∈ spherical A B w := by
  have hx : x ≠ 0 := fun e => h.2.1 o (congrFun e o)
  let c : ℂ := ↑(‖x‖⁻¹)
  have hp : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hc : ‖c‖ = ‖x‖⁻¹ := by
    rw [show c = (↑(‖x‖⁻¹) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  have hnc : ‖c‖ ≠ 0 := by rw [hc]; exact inv_ne_zero hp
  have hn := norm_ne_zero_iff.mp hnc
  refine ⟨c, hn, ?_, torus_scale h.2 hn⟩
  rw [norm_smul, hc, inv_mul_cancel₀ hp]

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
