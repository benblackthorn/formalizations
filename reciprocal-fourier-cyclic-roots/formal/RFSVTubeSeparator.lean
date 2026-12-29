module

public import RFSVTubeValues
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

namespace Realizes

variable {A σ ι : Type*} [CommRing A] [Algebra ℂ A]
variable {π : (A →ₐ[ℂ] ℂ) → σ → ℂ}

theorem separate_one (h : Realizes π) (χ₀ : A →ₐ[ℂ] ℂ) (x : A) :
    ∃ b : A, χ₀ b ≠ 0 ∧ ∀ χ : A →ₐ[ℂ] ℂ, π χ = π χ₀ → χ b ≠ 0 → χ x = χ₀ x := by
  classical
  obtain ⟨s, hs⟩ := h.finite_values x (π χ₀)
  let T := s.erase (χ₀ x)
  let b := ∏ y ∈ T, (x - algebraMap ℂ A y)
  have hb (χ : A →ₐ[ℂ] ℂ) : χ b ≠ 0 ↔ ∀ y ∈ T, χ x ≠ y := by
    simp only [b, map_prod, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
      Finset.prod_ne_zero_iff, sub_ne_zero]
  refine ⟨b, (hb χ₀).mpr ?_, ?_⟩
  · intro y hy
    exact (Finset.mem_erase.mp hy).1.symm
  · intro χ hχ hn
    by_contra hneq
    have hm : χ x ∈ T := Finset.mem_erase.mpr ⟨hneq, hs χ hχ⟩
    exact (hb χ).mp hn (χ x) hm rfl

/-- A single nonvanishing selector; it is not required to lift an idempotent. -/
theorem separate [Fintype ι] (h : Realizes π) (χ₀ : A →ₐ[ℂ] ℂ) (x : ι → A) :
    ∃ b : A, χ₀ b ≠ 0 ∧
      ∀ i, ∀ χ : A →ₐ[ℂ] ℂ, π χ = π χ₀ → χ (b * (x i - algebraMap ℂ A (χ₀ (x i)))) = 0 := by
  classical
  choose b hb hv using fun i => h.separate_one χ₀ (x i)
  refine ⟨∏ i, b i, ?_, ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun i _ => hb i
  · intro i χ hχ
    rw [map_mul, map_prod, map_sub, AlgHom.commutes]
    by_cases hn : χ (b i) = 0
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) hn, zero_mul]
    · rw [hv i χ hχ hn]
      simp

end Realizes

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
