module

public import RFEscapeComponent

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)

/-- Weighted evaluation of a projected form on the displacement from the limit. -/
noncomputable abbrev projectionTerm (p : Dual ℂ E →ₗ[ℂ] Dual ℂ E)
    (u z : E) (η : I → ℂ) (i : I) :=
  (η i / L i z) * p (L i) (z - u)

omit [FiniteDimensional ℂ E] in
/-- Project the *original* critical equation onto a block, then
evaluate at the displacement. The potentially singular terms cancel
exactly, before taking a limit. -/
theorem projected {u z : E} {R J : Finset I}
    (hr : Incident L u R) (hj : J ⊆ R) (η : I → ℂ)
    (ho : Ordinary L z) (hc : logForm L η z = 0)
    (p : Dual ℂ E →ₗ[ℂ] Dual ℂ E) (hp : ∀ i ∈ J, p (L i) = L i)
    (hq : ∀ i ∈ R, i ∉ J → p (L i) = 0) :
    (∑ i ∈ J, η i) + ∑ i ∈ Rᶜ, projectionTerm L p u z η i = 0 := by
  have ht : ∑ i ∈ J, η i = ∑ i ∈ R, projectionTerm L p u z η i := by
    calc
      _ = ∑ i ∈ J, projectionTerm L p u z η i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [projectionTerm, hp i hi, map_sub, (hr i).mpr (hj hi), sub_zero,
          div_mul_cancel₀ _ (ho i)]
      _ = _ := by
        refine Finset.sum_subset hj fun i hi hni => ?_
        rw [projectionTerm, hq i hi hni, LinearMap.zero_apply, mul_zero]
  rw [ht, Finset.sum_add_sum_compl]
  have hs : p (logForm L η z) (z - u) = 0 := by
    rw [hc, map_zero, LinearMap.zero_apply]
  simpa only [logForm, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, projectionTerm] using hs

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
