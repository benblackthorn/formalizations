module

public import RFAffinePoint

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The original homogeneous dlog equation, evaluated at supplied
reciprocals. It is not an equation for logarithms in a chosen branch. -/
noncomputable abbrev form (L : I → Dual ℂ E) (η : I → ℂ) (h : I → S) :
    E →ₗ[ℂ] S := ∑ i, (L i).smulRight (η i • h i)

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem form_apply (η : I → ℂ) (h : I → S) (y : E) :
    form L η h y = ∑ i, (η i * L i y) • h i := by
  rw [form, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L i y • (η i • h i) = _
  rw [← mul_smul, mul_comm]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem form_scale (η : I → ℂ) (h : I → S) (r : S) :
    form L η (r • h) = r • form L η h := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.smul_apply, form_apply, form_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm (η i * L i y) r (h i)

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem form_map {A : Type*} [CommRing A] [Algebra ℂ A] (f : S →ₐ[ℂ] A)
    (η : I → ℂ) (h : I → S) (y : E) :
    f (form L η h y) = form L η (f ∘ h) y := by
  simp only [form_apply, map_sum, map_smul, Function.comp_apply]

/-- Original points with all actual inverses and a specified gauge. -/
structure Normal (L : I → Dual ℂ E) (α : Dual ℂ E) (η : I → ℂ)
    (A : Type*) [CommRing A] [Algebra ℂ A] where
  /-- Normalized ambient coordinate functional. -/
  z : Ambient E A
  /-- Chosen inverses of the values of the arrangement forms. -/
  h : I → A
  gauge : z α = 1
  reciprocal : ∀ i, z (L i) * h i = 1
  critical : form L η h = 0

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
