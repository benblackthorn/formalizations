module

public import RFSVFiniteProduct

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Special

variable {A : Type*} [CommRing A] [Algebra ℂ A]

variable [Module.Finite ℂ A]

/-- One on the entire marked Artinian factor and zero on the others.
Idempotence is in A, not only modulo the nilradical. -/
theorem artin_mark (χ₀ : A →ₐ[ℂ] ℂ) :
    ∃ x : A, x * x = x ∧ χ₀ x = 1 ∧
      (∀ χ : A →ₐ[ℂ] ℂ, χ ≠ χ₀ → χ x = 0) ∧
      germ χ₀ x = 1 ∧ ∀ χ : A →ₐ[ℂ] ℂ, χ ≠ χ₀ → germ χ x = 0 := by
  classical
  obtain ⟨E, hE⟩ := artin_product (A := A)
  let z : (χ : A →ₐ[ℂ] ℂ) → AtCharacter χ := fun χ => if χ = χ₀ then 1 else 0
  obtain ⟨x, hx⟩ := E.surjective z
  have hon : germ χ₀ x = 1 := by rw [← hE, hx]; simp [z]
  have hoff (χ : A →ₐ[ℂ] ℂ) (hn : χ ≠ χ₀) : germ χ x = 0 := by
    rw [← hE, hx]
    exact ite_eq_right hn
  refine ⟨x, ?_, residue_one χ₀ x hon, fun χ hn => residue_zero χ x (hoff χ hn), hon, hoff⟩
  apply E.injective
  rw [map_mul, hx]
  funext χ
  by_cases h : χ = χ₀ <;> simp [z, h]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
