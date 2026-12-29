module

public import RFCircuitSolve

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (D : Circuit I E)

/-- Circuit row scaled by the ratio of its relation coefficient to its weight. -/
noncomputable abbrev Circuit.row (i : I) : Module.Dual ℂ E :=
  (D.c i / D.w i) • D.ell i

theorem Circuit.weighted (i : I) (x : E) : D.w i * D.row i x = D.c i * D.ell i x := by
  change D.w i * (D.c i / D.w i * D.ell i x) = _
  rw [← mul_assoc, mul_div_cancel₀ _ (D.w_ne i)]

theorem Circuit.row_sum (x : E) : ∑ i ∈ D.R, D.w i * D.row i x = 0 := by
  simp only [D.weighted, D.relation]

theorem Circuit.row_zero (i : I) (hi : i ∈ D.R) (x : E) :
    D.row i x = 0 ↔ D.ell i x = 0 := by
  change D.c i / D.w i * D.ell i x = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (div_ne_zero (D.c_ne i hi) (D.w_ne i))]

theorem Circuit.row_one (i : I) (hi : i ∈ D.R) (x : E) :
    D.row i x = 1 ↔ D.ell i x = D.w i / D.c i := by
  rw [eq_div_iff (D.c_ne i hi), mul_comm (D.ell i x), ← D.weighted]
  constructor
  · intro h
    rw [h, mul_one]
  · intro h
    exact mul_left_cancel₀ (D.w_ne i) (h.trans (mul_one _).symm)

theorem Circuit.row_relation (d : I → ℂ) (x : E) :
    ∑ i ∈ D.R, (D.c i * d i) * D.ell i x = ∑ i ∈ D.R, D.w i * d i * D.row i x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (D.c i), mul_comm (D.w i), mul_assoc, mul_assoc, D.weighted]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
