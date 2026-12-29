module

public import RFLocalRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Evaluate the basis angular equations on the algebra-valued tangent
itself. This finite contraction replaces any reducedness assumption. -/
theorem contract (x : ι → S) (d : I → S)
    (hp : ∀ i ∈ D.R, (1 + turn P b x (D.row i)) * d i = 1)
    (ha : ∀ k, ∑ i ∈ D.R, (D.w i * D.row i (b k)) • d i = 0) :
    ∑ i ∈ D.R, D.w i • (d i - 1) = 0 := by
  have h (i : I) (hi : i ∈ D.R) :
      D.w i • (d i - 1) = -∑ k, x k * ((D.w i * D.row i (b k)) • d i) := by
    have he : d i - 1 = -(turn P b x (D.row i) * d i) := by
      have hi' := hp i hi
      rw [add_mul, one_mul] at hi'
      rw [← hi']
      ring
    rw [he, smul_neg, turn, Finset.sum_mul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, Finset.sum_comm]
  simp only [← Finset.mul_sum, ha, mul_zero, Finset.sum_const_zero, neg_zero]

omit [Fintype ι] in
/-- Subtract the original circuit dependence. -/
theorem centered (d : I → S)
    (ha : ∀ k, ∑ i ∈ D.R, (D.w i * D.row i (b k)) • d i = 0) (k : ι) :
    ∑ i ∈ D.R, (D.w i * D.row i (b k)) • (d i - 1) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ha, ← Finset.sum_smul, D.row_sum,
    zero_smul, sub_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
