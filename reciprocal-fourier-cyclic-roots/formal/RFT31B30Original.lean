module

public import RFT31B30Mirror
public import RFT31A30Original

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

theorem inverse_twelve30 {q : ℂ} (hq : IsPrimitiveRoot q 12) :
    IsPrimitiveRoot q⁻¹ 12 := by
  have e : q^11 = q⁻¹ := by
    apply mul_left_cancel₀ (hq.ne_zero (by decide))
    rw [← pow_succ', hq.pow_eq_one, mul_inv_cancel₀ (hq.ne_zero (by decide))]
  rw [← e]
  exact hq.pow_of_coprime 11 (by decide)

/-- Both primitive inputs are now unchanged. The twist is −z,
not z⁻¹ once the original ω is restored. -/
theorem lag_B30 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nz : z ≠ 0) (k : Label) :
    lagAt p30B q ω z k = lagAt p30A q ω (-z) k := by
  have nq := hq.ne_zero (by decide)
  have ni : IsPrimitiveRoot q⁻¹ 12 := inverse_twelve30 hq
  have nv : q^3*(-z) ≠ 0 := mul_ne_zero (pow_ne_zero 3 nq) (neg_ne_zero.mpr nz)
  have hc : (q⁻¹)^3 = -q^3 := by
    rw [inv_pow]
    apply mul_left_cancel₀ (pow_ne_zero 3 nq)
    rw [mul_inv_cancel₀ (pow_ne_zero 3 nq),mul_neg,← pow_add,colour_six hq,neg_neg]
  have h : (q⁻¹)^3*z = q^3*(-z) := by rw [hc,neg_mul,mul_neg]
  have nv' : (q⁻¹)^3*z ≠ 0 := h.symm ▸ nv
  rw [lag_colour30 data_B30 hω, lag_A30 ni hω nv', lag_A30 hq hω nv, h]

theorem residual_B30 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nz : z ≠ 0) (S : Mask) (tgt : ℤ) :
    residual p30B q ω z S tgt = residual p30A q ω (-z) S tgt := by
  unfold residual
  apply congrArg (fun t : ℂ => t - 26*(tgt : ℂ))
  apply Finset.sum_congr rfl
  intro k _
  exact lag_B30 hq hω nz k

theorem avoids_B30 : Avoids p30B := by
  intro q ω z hq hω hz S hs hl tgt hzero
  obtain ⟨nz,_,_⟩ := torsion_phase hq hz
  obtain ⟨n,hn,e⟩ := hz
  have ht : ∃ m : ℕ, 0 < m ∧ (-z)^m = 1 := by
    refine ⟨2*n, Nat.mul_pos (by decide) hn, ?_⟩
    rw [pow_mul, neg_sq, ← pow_mul, Nat.mul_comm 2 n, pow_mul, e, one_pow]
  exact avoids_A30 q ω (-z) hq hω ht S hs hl tgt
    ((residual_B30 hq hω nz S tgt).symm.trans hzero)

end RFT31.OriginalSix.Pilot
