module

public import RFCircuitData

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (D : Circuit I E)

/-- An arbitrary prescription on the single-deletion family is attained.
Extend its linear functional from the span, then use finite-dimensional
duality. No relabelling of the remaining forms is needed. -/
theorem Circuit.prescribe (a : I) (ha : a ∈ D.R) (z : I → ℂ) :
    ∃ x : E, ∀ i ∈ D.R, i ≠ a → D.ell i x = z i := by
  let b := Module.Basis.span (D.deletion a ha)
  let t := fun i : ↥(D.R.erase a) => z i.val
  obtain ⟨φ, he⟩ := (b.constr ℂ t).exists_extend
  refine ⟨(Module.evalEquiv ℂ E).symm φ, ?_⟩
  intro i hi hn
  let k : ↥(D.R.erase a) := ⟨i, Finset.mem_erase.mpr ⟨hn, hi⟩⟩
  have h := DFunLike.congr_fun he (b k)
  change φ (b k : Module.Dual ℂ E) = b.constr ℂ t (b k) at h
  rw [Module.Basis.constr_basis] at h
  rw [Module.apply_evalEquiv_symm_apply]
  have hb : (b k : Module.Dual ℂ E) = D.ell i :=
    Module.Basis.coe_span_apply (D.deletion a ha) k
  rwa [hb] at h

theorem Circuit.relation_zero_at (a : I) (ha : a ∈ D.R) (d : I → ℂ) (hd : d a = 0)
    (h : ∀ x, ∑ j ∈ D.R, d j * D.ell j x = 0) : ∀ i ∈ D.R, d i = 0 := by
  intro i hi
  by_cases he : i = a
  · rwa [he]
  obtain ⟨x, hx⟩ := D.prescribe a ha (fun j => if j = i then 1 else 0)
  have hi' : D.ell i x = 1 := (hx i hi he).trans (ite_eq_left rfl)
  have off (j : I) (hj : j ∈ D.R) (hne : j ≠ i) : d j * D.ell j x = 0 := by
    by_cases hja : j = a
    · rw [hja, hd, zero_mul]
    · rw [hx j hj hja, ite_eq_right hne, mul_zero]
  have hs := Finset.sum_eq_single_of_mem i hi off
  rwa [h x, hi', mul_one, eq_comm] at hs

theorem Circuit.c_ne (a : I) (ha : a ∈ D.R) : D.c a ≠ 0 := by
  intro h
  obtain ⟨i, hi, hne⟩ := D.some_coeff
  exact hne (D.relation_zero_at a ha D.c h D.relation i hi)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
